"""Build the library and verify Lean's axiom reports, or forward arguments to Lake."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
AUDIT = Path("scripts/FinitaryAxiomAudit.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    if sys.argv[1:]:
        return subprocess.call(["lake", *sys.argv[1:]], cwd=ROOT)

    status = subprocess.call(["lake", "build"], cwd=ROOT)
    if status:
        return status

    source = (ROOT / AUDIT).read_text(encoding="utf-8")
    expected = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    if not expected or len(set(expected)) != len(expected):
        sys.exit("The audit list is empty or contains duplicate declarations.")

    result = subprocess.run(
        ["lake", "env", "lean", str(AUDIT)], cwd=ROOT,
        stdout=subprocess.PIPE, encoding="utf-8",
    )
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        return result.returncode

    # Lean wraps long lists of axioms across several lines.
    reports = re.findall(
        r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        result.stdout, re.MULTILINE,
    )
    if sorted(name for name, _ in reports) != sorted(expected):
        sys.exit("Incomplete axiom report. Run lake env lean scripts/FinitaryAxiomAudit.lean for details.")

    for name, raw in reports:
        axioms = {item.strip() for item in raw.split(",") if item.strip()}
        unexpected = axioms - ALLOWED
        if unexpected:
            sys.exit(f"Unexpected axioms for {name}: {', '.join(sorted(unexpected))}")

    print(f"Verified axiom dependencies of {len(reports):,} declarations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
