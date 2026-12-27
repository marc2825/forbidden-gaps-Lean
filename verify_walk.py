"""Build and audit the Section 5 neutral-letter results and the graph comparison.

Run from the cumulative source tree with Python 3.10+ and Lean 4.24.0.
The full verification script remains verify.py. Only two older declarations
are queried here to check agreement with the imported graph dependency.
"""

from pathlib import Path
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True
import verify

ROOT = Path(__file__).resolve().parent
MODULES = ["WalkGraph", "WalkFactors", "WalkFront", "WalkSweep", 
           "WalkBlocks", "WalkObstruction", "WalkComponent", "WalkTheorem", 
           "WalkCompatibility"]
BASELINE = ["Words.Swap.perm", "Words.Reach.perm"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(name):
    return (ROOT/name).read_text(encoding="utf-8")


def main():
    names = verify.collect()
    calls = [line.split()[-1] for line in read("Audit.lean").splitlines()
             if line.startswith("#print axioms ")]
    require(calls == names, "Unexpected global audit order")
    added = [name for mod in MODULES for name in
             verify.declarations(read(f"ForbiddenGaps/{mod}.lean"))]
    require(len(added) == 89 and names[1787:1876] == added, "Unexpected module coverage")
    reference = read("AXIOMS.txt").splitlines()
    require(len(reference) == len(names), "Missing reference entries")
    expected = dict(zip(names, reference))
    commands = ["import ForbiddenGaps.WalkCompatibility", ""]
    commands.extend("#print axioms " + name for name in BASELINE + added)
    require(read("WalkAudit.lean").splitlines() == commands, "Unexpected walk audit commands")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for module in ["Words", *MODULES]:
        subprocess.run(["lake", "build", "ForbiddenGaps."+module],
                       cwd=ROOT, env=env, check=True)
    result = subprocess.run(["lake", "env", "lean", "-j1", "-DElab.async=false", "WalkAudit.lean"],
                            cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE,
                            encoding="utf-8")
    lines = result.stdout.splitlines()
    require(len(lines) == len(BASELINE + added), "Unexpected number of reports")
    for name, line in zip(BASELINE + added, lines):
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                             r"does not depend on any axioms)", line)
        require(match and match[1] == name, "Unexpected axiom report for "+name)
        dependencies = {s.strip() for s in (match[2] or "").split(",") if s.strip()}
        require(dependencies <= verify.allowed, "Unexpected dependency for "+name)
        require(line == expected[name], "Changed axiom report for "+name)
    print(result.stdout, end="")
    print("Checked 89 new theorems and 2 common graph declarations.")


if __name__ == "__main__":
    main()
