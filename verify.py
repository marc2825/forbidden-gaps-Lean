"""Build the project, audit every public theorem and reject unexpected axioms.

Checks performed (the script exits with a non-zero status on any failure):

1. Every module under ForbiddenGaps/ is imported by ForbiddenGaps.lean, so that
   `lake build` elaborates all of them.
2. Outside comments, no source file contains a placeholder or an escape hatch:
   sorry, admit, an axiom declaration, native_decide, unsafe, implemented_by,
   extern, opaque, or the option debug.skipKernelTC.
3. The set of `theorem`/`lemma` declarations (with their fully qualified names,
   computed from the enclosing namespaces) equals the set of names audited by
   Audit.lean, and every audited name is printed by `#print axioms`. A line outside
   comments that mentions `theorem` or `lemma` but is not a declaration the parser
   understands (for example a `private theorem`) is rejected.
4. `lake build` succeeds, and the transitive axioms of every theorem are among
   propext, Classical.choice and Quot.sound.

Usage:
  python3 verify.py                  # full check
  python3 verify.py --serial         # build project modules in order, one Lean thread
  python3 verify.py --batch-audit    # run all axiom commands in smaller groups
  python3 verify.py --batch-audit --isolate-from RootNeighborhood
                                     # one process per module from this point
  python3 verify.py --write-audit    # regenerate Audit.lean from the sources
  python3 verify.py --log FILE       # also save the `#print axioms` output
"""
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
forbidden = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|'
                       r'opaque|skipKernelTC)\b')
decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)")


def strip_comments(text):
    """Remove Lean comments (nested block comments and line comments)."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            out.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text.startswith('--', i):
            while i < n and text[i] != '\n':
                i += 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise SystemExit('Unterminated block comment')
    return ''.join(out)


def declarations(text):
    """Fully qualified theorem names, tracking `namespace`, `section` and `end`."""
    stack, names = [], []
    for line in strip_comments(text).splitlines():
        s = line.strip()
        m = re.match(r'namespace\s+([\w.]+)', s)
        if m:
            stack.append(('ns', m.group(1)))
            continue
        m = re.match(r'(?:noncomputable\s+)?section(?:\s+([\w.]+))?\s*$', s)
        if m:
            stack.append(('sec', m.group(1) or ''))
            continue
        m = re.match(r'end(?:\s+([\w.]+))?\s*$', s)
        if m:
            if not stack:
                raise SystemExit('Unbalanced end')
            kind, name = stack.pop()
            if m.group(1) and m.group(1) != name:
                raise SystemExit(f'end {m.group(1)} closes {kind} {name}')
            continue
        m = decl.match(line)
        if m:
            prefix = '.'.join(n for k, n in stack if k == 'ns')
            names.append((prefix + '.' if prefix else '') + m.group(1))
        elif re.search(r'\b(?:theorem|lemma)\b', line):
            # Refuse declarations the parser does not understand (for example `private`
            # or indented theorems), so that no theorem escapes the audit.
            raise SystemExit('Unparsed theorem declaration: ' + s)
    if stack:
        raise SystemExit('Unclosed namespace or section')
    return names


def module_order():
    """Modules in the order imported by the root file."""
    mods = re.findall(r'^import ForbiddenGaps\.(\w+)', (root/'ForbiddenGaps.lean').read_text(
        encoding='utf-8'), re.M)
    files = sorted(p.stem for p in (root/'ForbiddenGaps').glob('*.lean'))
    if any(p.parent != root/'ForbiddenGaps' for p in (root/'ForbiddenGaps').rglob('*.lean')):
        sys.exit('Use the flat module layout covered by this audit')
    if len(mods) != len(set(mods)) or set(mods) != set(files):
        sys.exit('Module list and files differ')
    return mods


def collect():
    for filename in ['ForbiddenGaps.lean', 'Audit.lean']:
        if filename == 'Audit.lean' and '--write-audit' in sys.argv:
            continue
        src = strip_comments((root/filename).read_text(encoding='utf8'))
        for row in src.splitlines():
            if not row.strip():
                continue
            pattern = (r'import ForbiddenGaps\.\w+' if filename == 'ForbiddenGaps.lean'
                       else r'import ForbiddenGaps|#print axioms [\w.?]+')
            if not re.fullmatch(pattern, row):
                sys.exit('Unexpected command in '+filename+': '+row)
    names = []
    for mod in module_order():
        text = (root/'ForbiddenGaps'/(mod + '.lean')).read_text(encoding='utf-8')
        bad = forbidden.search(strip_comments(text))
        if bad:
            sys.exit(f'Inspect untrusted construct "{bad.group(1)}" in {mod}.lean')
        names += declarations(text)
    if not names:
        sys.exit('No theorem declarations')
    if len(names) != len(set(names)):
        sys.exit('Duplicate declaration names')
    return names


def batch_audit(names, run_group=subprocess.run):
    """Use the same audit commands in import order, at most 24 modules per run.

    Query Lake for its selected compiler and search path once. Let Lake exit
    before starting each single-threaded compiler. All theorem names, requests,
    and transitive axiom reports are checked by the same code as a single run.
    The optional runner lets a local scheduler wait for RAM between groups.
    Its inputs and returned CompletedProcess follow subprocess.run.
    """
    import json

    probe = ("import json, os, shutil; "
             "print(json.dumps([shutil.which('lean'), os.environ['LEAN_PATH']]))")
    data = subprocess.check_output(['lake', 'env', sys.executable, '-c', probe],
                                   cwd=root, encoding='utf-8')
    compiler, search_path = json.loads(data)
    if not compiler:
        sys.exit('Cannot locate the compiler selected by Lake')
    env = dict(os.environ, LEAN_PATH=search_path, LEAN_NUM_THREADS='1')
    lines = (root/'Audit.lean').read_text(encoding='utf-8').splitlines()
    commands = {line.split()[-1]: line for line in lines if line.startswith('#print axioms ')}
    mods = module_order()
    requested, output = [], []
    # Isolate a memory-intensive suffix without repeating imports for
    # each of the smaller, earlier modules. Preserve declaration order.
    split = len(mods)
    if '--isolate-from' in sys.argv:
        start = sys.argv.index('--isolate-from') + 1
        if start >= len(sys.argv) or sys.argv[start] not in mods:
            sys.exit('--isolate-from requires a project module name')
        split = mods.index(sys.argv[start])
    for offset in [*range(0, split, 24), *range(split, len(mods))]:
        end = min(offset + 24, split) if offset < split else offset + 1
        group = mods[offset:end]
        source = ['import ForbiddenGaps.' + mod for mod in group]
        for mod in group:
            path = root/'ForbiddenGaps'/(mod + '.lean')
            for name in declarations(path.read_text(encoding='utf-8')):
                requested.append(name)
                source.append(commands[name])
        print(f'Auditing modules {offset+1} to {offset+len(group)} of {len(mods)}', flush=True)
        result = run_group([compiler, '-j1', '-DElab.async=false', '--stdin'],
                                input='\n'.join(source) + '\n', env=env, cwd=root,
                                stdout=subprocess.PIPE, encoding='utf-8')
        if result.returncode:
            sys.exit(result.stdout or f'Lean stopped with status {result.returncode}')
        output.append(result.stdout)
    if requested != names:
        sys.exit('Audit batches do not cover the declaration list in order')
    return ''.join(output)


def main(run_group=subprocess.run):
    if '--isolate-from' in sys.argv and '--batch-audit' not in sys.argv:
        sys.exit('--isolate-from requires --batch-audit')
    names = collect()
    if '--write-audit' in sys.argv:
        body = 'import ForbiddenGaps\n\n' + ''.join(f'#print axioms {n}\n' for n in names)
        (root/'Audit.lean').write_text(body, encoding='utf-8')
        print(f'Wrote Audit.lean with {len(names)} theorems.')
        return
    audit = re.findall(r'^#print axioms ([^\s]+)', (root/'Audit.lean').read_text(
        encoding='utf-8'), re.M)
    if set(audit) != set(names) or len(audit) != len(names):
        sys.exit('Audit.lean does not list exactly the declared theorems: ' +
                 str(sorted(set(audit) ^ set(names))))
    if '--serial' in sys.argv:
        # A cold build of independent project targets can run several Lean
        # processes at once. Warm the targets in import order before the root.
        os.environ['LEAN_NUM_THREADS'] = '1'
        for mod in module_order():
            subprocess.run(['lake', 'build', 'ForbiddenGaps.' + mod], cwd=root, check=True)
    subprocess.run(['lake', 'build'], cwd=root, check=True)
    if '--batch-audit' in sys.argv:
        log = batch_audit(names, run_group)
    else:
        log = subprocess.run(['lake', 'env', 'lean', 'Audit.lean'], cwd=root, check=True,
                             stdout=subprocess.PIPE, encoding='utf-8').stdout
    print(log, end='')
    if '--log' in sys.argv:
        Path(sys.argv[sys.argv.index('--log') + 1]).write_text(log, encoding='utf-8')
    actual = set()
    pattern = (r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
               r"does not depend on any axioms)")
    for n, axioms in re.findall(pattern, log):
        extra = {a.strip() for a in axioms.split(',')} - allowed - {''}
        if extra:
            sys.exit('Unexpected dependencies in ' + n + ' ' + str(extra))
        if n in actual:
            sys.exit('Duplicate axiom output for '+n)
        actual.add(n)
    if set(names) != actual:
        sys.exit('Mismatch between declared and audited names ' + str(set(names) ^ actual))
    print(f'Checked {len(names)} theorems.')


if __name__ == '__main__':
    main()
