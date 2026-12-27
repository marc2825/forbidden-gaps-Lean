"""Check the exact Section 6 sources and audit lines in the cumulative tree.

Works offline with Lean 4.24.0 installed. All temporary build products live
outside the source tree. This checks the Section 6 extension and its two
dependencies. Use verify.py for the complete project.
"""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
import verify

ROOT = Path(__file__).resolve().parent


def require(test, reason):
    if not test:
        raise SystemExit(reason)


def read(name):
    return (ROOT/name).read_text(encoding="utf-8")


def main():
    names = verify.collect()
    calls = [s.split()[-1] for s in read("Audit.lean").splitlines()
             if s.startswith("#print axioms ")]
    reference = read("AXIOMS.txt").splitlines()
    require(calls == names == [s.split("'")[1] for s in reference], "Cumulative audit mismatch")
    modules = ["WalkGraph", "WalkFactors"] + verify.module_order()[287:321]
    require(len(modules) == 36 and modules[-1] == "EqMinimum", "Unexpected module list")
    targets = [n for m in modules for n in
               verify.declarations(read(f"ForbiddenGaps/{m}.lean"))]
    require(len(targets) == 292 and targets[25:] == names[1876:2143], "Unexpected theorem list")
    expected = dict(zip(names, reference))
    with TemporaryDirectory(prefix="equal-ends-") as d:
        root = Path(d)
        (root/"ForbiddenGaps").mkdir()
        (root/"lean-toolchain").write_text(read("lean-toolchain"), encoding="utf8")
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(root))
        opts = dict(cwd=root, env=env, check=True, encoding="utf8")
        cmd = ["lean", "-j1", "-DElab.async=false"]
        for m in modules:
            mod = "ForbiddenGaps/" + m
            print("Checking", m, flush=True)
            (root/(mod+".lean")).write_text(read(mod+".lean"), encoding="utf8")
            subprocess.run(cmd+["-o", mod+".olean", mod+".lean"], **opts)
        query = "\n".join(["import ForbiddenGaps."+m for m in modules] +
                          ["#print axioms "+n for n in targets]) + "\n"
        log = subprocess.run(cmd+["--stdin"], input=query, stdout=subprocess.PIPE, **opts).stdout
        records = log.splitlines()
        require(records == [expected[n] for n in targets], "Unexpected report, order or dependency")
        for n, line in zip(targets, records):
            tail = line[len("'"+n+"' "):]
            if tail == "does not depend on any axioms":
                continue
            prefix = "depends on axioms: ["
            require(tail.startswith(prefix) and tail.endswith("]"), "Invalid report for "+n)
            require(set(tail[len(prefix):-1].split(", ")) <= verify.allowed,
                    "Unexpected dependency for "+n)
        print(log, end="")
        print("Checked 267 new declarations and 25 shared declarations.")


if __name__ == "__main__":
    main()
