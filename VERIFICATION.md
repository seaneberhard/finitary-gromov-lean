# Verification of the growth theorem

**Common range for the absolute and relative bounds**

$$
0<\alpha<4.
$$

The [Lean statements](powergap/PowerGap/UniformAssemble.lean),
[proof in natural language](paper/growth-gap.pdf) and
[TeX source](paper/growth-gap.tex) belong to the same snapshot.
Theorem 1.4 corresponds to `Growth.Uniform.common_below_four`.
It gives one pair of positive coefficients on each interval
$0<\alpha\le\beta$ with fixed $0<\beta<4$. Corollary 1.5
corresponds to `Growth.Uniform.uniform_rate` and
`Growth.Uniform.common_diameter_rate`. In particular the common
asymptotic exponent is $4-o(1)$. This leaves open exponent four
with a positive constant.

For $0<\alpha\le15/4$, [Main](powergap/PowerGap/Main.lean) supplies
the [absolute certificate](powergap/PowerGap/Certificate.lean)
with the coefficient in [ExactPacking](powergap/PowerGap/ExactPacking.lean)
and equation (1) of the PDF. The
[relative certificate](powergap/PowerGap/RatioComplete.lean) uses
a second coefficient throughout that interval, chosen in
[RatioCertified](powergap/PowerGap/RatioCertified.lean). See also
the [two-radius statements](powergap/PowerGap/RatioBetween.lean).

## Relative diameter of finite simple groups

Corollary 1.3 of the PDF uses the unit ball $S=B_A(1)$ and the original
generating set $A$. [RatioBetween](powergap/PowerGap/RatioBetween.lean)
bounds the logarithm of the diameter with denominator $|S|$ when
the diameter exceeds two. [RatioDiameterConsequences](powergap/PowerGap/RatioDiameterConsequences.lean)
proves the version with $|A|$, the two statements for all diameters
with a cutoff of two, and the comparison with
[Breuillard–Tointon, Corollary 1.4](https://arxiv.org/pdf/1506.00886#page=3).
`endpoint_relative_diameter` in [Main](powergap/PowerGap/Main.lean)
specializes the $|A|$ bound to $15/4$. For the full range use
[UniformAssemble](powergap/PowerGap/UniformAssemble.lean).
[UniformIndex](powergap/PowerGap/UniformIndex.lean) proves the
asymptotic diameter statement for $y=\log(|G|/|A|)$ and
its generalization using $|B_A(r)|$.

## Checks completed on 28 December 2026

The Lake build, axiom audit and fresh kernel replay all passed under Lean 4.36.0.
The axiom audit covered 562,945 theorems across 11,286 modules.

The [audit](powergap/scripts/Audit.lean) includes 11,089 individual type and
axiom reports. This list includes selected reports on the public theorems and
the packing argument. A separate pass checks the axioms of every local
declaration, including definitions and private lemmas. The only axioms reported by `certified_upto`,
`certified_endpoint`, `certified_relative_upto`,
`certified_relative_endpoint`, `endpoint_diameter`, `endpoint_relative_diameter`,
`Growth.Uniform.common_below_four`, `Growth.Uniform.uniform_rate` and
`Growth.Uniform.common_diameter_rate` are `propext`, `Classical.choice`
and `Quot.sound`. The build reported deprecation and linter warnings.
The fresh replay includes PowerGap and all its dependencies.
The accompanying PDF is a mathematical
exposition, with a section relating its estimates to the exact Lean
parameters.

## Reproduce the milestone

Use Git, Bash and elan. Keep the [pinned manifest](powergap/lake-manifest.json)
intact. The first build needs network access for the dependencies and
enough disk space for Lean, Mathlib and PowerGap. From a clean checkout run

```sh
git rev-parse HEAD
git rev-parse 'HEAD^{tree}'
bash scripts/check-release.sh --fresh
```

The script prints the verified commit and Git tree when the checkout
is clean at the beginning and end. For a manually installed toolchain,
set `POWERGAP_BIN` to its absolute `bin` directory. To run the same checks
inside `powergap/`, use `bash scripts/check.sh --fresh`.

## Replaying on a machine with a low memory map limit

The verification machine allows 65,530 memory mappings per process.
We ran the source checks and Lake build from the original check script.
To stay below this limit, we then left the optional PowerGap compiler IR
off the Lean search path for both the audit and the fresh kernel replay.
The commands below use the stock Lean tools. They require every PowerGap
olean file, including the server and private parts, and verify file
identity before the audit, between checks and after replay. All
dependencies stay on their original search paths.
The [Lean importer](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Environment.lean)
loads the module data when no separate IR files are present. The checker
uses Lean's fresh kernel replay, which checks safe, non-partial
declarations starting from an empty environment.

The audit looks up 11,089 distinct fully qualified names in a batch.
For each it retrieves the complete signature and calls Lean's
`collectAxioms`. The raw display used on this machine writes
the type expressions without notation. The order of the names and
every axiom list are checked. A separate traversal still checks
the dependencies of every local declaration. The audit runs with
warnings treated as errors.
On the shared verification machine the second Python script accepted
optional paths to the resource logs of other checks, to stagger the
starts of memory-intensive replays. This only affects the start time.
No arguments are needed for a single checkout.
The four mimalloc settings below control the stock
allocator on this machine. These settings can be omitted on machines
with more memory.

After the successful audit, the first attempt at the fresh replay
stopped with exit code 247 during memory pressure. The kernel replay
was run again from the beginning. We checked all 33,861 olean
parts against the inventory from the original build by device,
inode, size and modification time before and after this separate run.
It used the same hard-link method, imports and stock checker command shown
below, with `MIMALLOC_PURGE_DELAY=8` for this run.

Use Python 3 and a filesystem that supports hard links. Run from
`powergap/` after installing the pinned toolchain and dependencies.

```sh
set -e
export MIMALLOC_ALLOW_THP=0 MIMALLOC_PURGE_DECOMMITS=1 MIMALLOC_PURGE_DELAY=30
export MIMALLOC_ARENA_MAX_OBJECT_SIZE=4096KiB
python3 -B - <<'PY'
from pathlib import Path
import subprocess
path = "scripts/check.sh"
text = Path(path).read_text()
prefix, sep, tail = text.partition("lake env lean -DwarningAsError=true scripts/Audit.lean\n")
if not sep or tail != "if [[ \"${1:-}\" = \"--fresh\" ]]; then\n  lake env leanchecker --fresh -v PowerGap\nfi\n":
    raise ValueError("Unexpected check script")
# Run the complete source checks and Lake build from the original script.
subprocess.run(["bash", "-c", prefix, path], check=True)
print("Completed scripts/check.sh source checks and Lake build with exit status 0", flush=True)
PY
lake env python3 -B - <<'PY'
#!/usr/bin/env python3
"""Run the stock Lean audit and fresh checker on the complete set of PowerGap olean files.

Invoke from powergap with lake env python3 <path to this file>. All built
PowerGap modules, including server and private parts, are required. This
sets two display options for the audit and changes where the checker finds those files. There is no compiler IR
in the temporary directory. The project build, imports of dependencies,
and the checker binary are unchanged.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def main():
    build = Path.cwd() / ".lake/build/lib/lean"
    paths = os.environ["LEAN_PATH"].split(os.pathsep)
    require(paths.count(str(build)) == 1, "unexpected Lean search path")
    modules = [Path("PowerGap")] + sorted(p.with_suffix("") for p in Path("PowerGap").glob("*.lean"))
    parts = [m.with_suffix(s) for m in modules for s in (".olean", ".olean.server", ".olean.private")]
    found = {p.relative_to(build) for p in (build / "PowerGap").glob("*.olean")}
    require(found == {p.with_suffix(".olean") for p in modules[1:]}, "source/build module mismatch")
    with tempfile.TemporaryDirectory(prefix="powergap-replay-", dir=".lake/build") as d:
        mirror = Path(d).absolute()
        (mirror / "PowerGap").mkdir()
        def verify():
            for f in parts:
                require((mirror / f).samefile(build / f), "file identity mismatch for " + str(f))
            print("Verified all", len(parts), "olean parts for", len(modules), "PowerGap modules, including the root.", flush=True)
        for f in parts:
            os.link(build / f, mirror / f)
        verify()
        paths[paths.index(str(build))] = str(mirror)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
        print("Running lean -DwarningAsError=true -Dpp.fullNames=true -Dpp.raw=true scripts/Audit.lean with every olean part and no project compiler IR", flush=True)
        result = subprocess.run(["lean", "-DwarningAsError=true", "-Dpp.fullNames=true", "-Dpp.raw=true", "scripts/Audit.lean"], env=env)
        verify()
        if result.returncode:
            return result.returncode
        print("Completed lean -DwarningAsError=true -Dpp.fullNames=true -Dpp.raw=true scripts/Audit.lean with exit status 0", flush=True)
        if len(sys.argv) > 1:
            # Optional resource scheduling on a shared build machine.
            print("Waiting for a staggered start for the kernel replay", flush=True)
            while True:
                waiting = [log for log in sys.argv[1:] if ' UTC Exit ' not in Path(log).read_text()]
                if len(waiting) > 1:
                    time.sleep(20)
                    continue
                for log in waiting:
                    lines = Path(log).read_text().splitlines()
                    if any(" UTC Exit " in line for line in lines):
                        continue
                    samples = [line for line in lines if " leanchecker RSS," in line]
                    ticks = int(samples[-1].split()[-2]) if samples else 0
                    break
                else:
                    break
                if 345000 <= ticks <= 510000:
                    break
                time.sleep(20)
            print("Resource scheduling complete", flush=True)
        print("Running leanchecker --fresh -v PowerGap with every olean part and no project compiler IR", flush=True)
        ret = subprocess.run(["leanchecker", "--fresh", "-v", "PowerGap"], env=env)
        verify()
        return ret.returncode

if __name__ == "__main__":
    sys.exit(main())
PY
```

## Identify the checked files

These SHA-256 digests identify the files at this milestone. Run the
commands from the repository root with Bash and GNU coreutils.

```sh
export LC_ALL=C
sha256sum powergap/lean-toolchain powergap/lakefile.toml powergap/lake-manifest.json powergap/PowerGap.lean powergap/PowerGap/*.lean powergap/scripts/Audit.lean powergap/scripts/check.sh | sha256sum
sha256sum paper/growth-gap.pdf paper/growth-gap.tex
sha256sum powergap/lake-manifest.json
```

The first line of output identifies the full set of PowerGap inputs
and its verification scripts. The remaining lines identify the supplied
PDF, TeX source and Lake manifest.

```text
c67d5bbd81d81b89be5f70ea076a1ffffca928bca6ebffaee696a7c9c5a5ce92  -
4d7c826b028b6d1ae3b7df6607d3a634187c18a0c35f06f67d4c14a2b67413e0  paper/growth-gap.pdf
ad3136bb4f8dd30359cc373b55110a5dc1721b5ef11ea01a09ec7f4978224238  paper/growth-gap.tex
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. A rebuilt PDF may differ in metadata or fonts.
The digest above is for the committed PDF.

The [preceding public snapshot](https://github.com/seaneberhard/finitary-gromov-lean/blob/f3553aaa6a5b2cc8a667a9a2f283d9f6a10bd385/VERIFICATION.md)
records the verification of the common exponent $15/4$.
