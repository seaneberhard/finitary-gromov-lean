# Verification of the growth milestone

**Common logarithmic exponent**

$$
0<\alpha\le \frac{15}{4}.
$$

The [Lean certificate](powergap/PowerGap/Main.lean),
[statement](powergap/PowerGap/Certificate.lean),
[proof in natural language](paper/growth-gap.pdf) and
[TeX source](paper/growth-gap.tex) belong to the same snapshot.
The absolute and relative results reach the same endpoint. The absolute
theorem uses one coefficient for the
full range of exponents. Its explicit value is given in
[ExactPacking](powergap/PowerGap/ExactPacking.lean) and equation (1)
of the PDF. The [relative theorem](powergap/PowerGap/RatioComplete.lean)
uses a second positive coefficient throughout that same range, chosen in
[RatioCertified](powergap/PowerGap/RatioCertified.lean). See also the
[two-radius statements](powergap/PowerGap/RatioBetween.lean).

## Relative diameter of finite simple groups

Corollary 1.3 of the PDF uses the unit ball $S=B_A(1)$ and the original
generating set $A$. [RatioBetween](powergap/PowerGap/RatioBetween.lean)
bounds the logarithm of the diameter with denominator $|S|$ when
the diameter exceeds two. [RatioDiameterConsequences](powergap/PowerGap/RatioDiameterConsequences.lean)
proves the version with $|A|$, the two statements for all diameters
with a cutoff of two, and the comparison with
[Breuillard–Tointon, Corollary 1.4](https://arxiv.org/pdf/1506.00886#page=3).
`endpoint_relative_diameter` in [Main](powergap/PowerGap/Main.lean)
specializes the $|A|$ bound to the endpoint.

## Checks completed on 28 December 2026

| Project | Toolchain | Checks passed |
| --- | --- | --- |
| PowerGap | Lean 4.36.0 | Lake build, standard-axiom audit of 558,850 theorems across 11,267 modules, fresh kernel replay including dependencies |
| Vtlean | Lean 4.34.0-rc1 | Lake build, 120 general growth reports, 40 finite simple group reports, three alternating group reports and the WordDiameter example |

The [audit](powergap/scripts/Audit.lean) includes 9,427 individual type and
axiom reports. This list includes selected reports on the public theorems and
the packing argument. A separate pass checks the axioms of every local
declaration, including definitions and private lemmas. The only axioms reported by `certified_upto`,
`certified_endpoint`, `certified_relative_upto`,
`certified_relative_endpoint`, `endpoint_diameter` and `endpoint_relative_diameter` are `propext`, `Classical.choice`
and `Quot.sound`. Both builds report deprecation and linter warnings.
The PowerGap audit and fresh replay completed with exit status zero. The fresh replay applies to PowerGap and its imports.
It checks the formal proof. The accompanying PDF is a mathematical
exposition, with a section relating its estimates to the exact Lean
parameters.

PowerGap was rebuilt and replayed for this snapshot. The independent
Vtlean checks ran on 24 December 2026. Before and after this PowerGap
run, all 101 files used by Vtlean were compared byte for byte with
the inputs to that successful run. They include the toolchain pin,
manifest, Lake configuration, scripts, examples and Lean sources.
To check their joint SHA-256 digest, run the following in the repository
root with GNU tools.

```sh
export LC_ALL=C
find Vtlean Vtlean.lean examples scripts lakefile.toml lake-manifest.json lean-toolchain -type f | sort | xargs sha256sum | sha256sum
```

The expected digest is
`836a15bca89606ccae2c0294156f1e9853ed93087801a482285584922fcebb1d`.

## Reproduce the milestone

Keep both manifests intact and use Git, Bash and elan. A first build
needs network access to fetch dependencies and sufficient space for
both toolchains and both Mathlib builds. From a clean checkout run

```sh
git rev-parse HEAD
git rev-parse 'HEAD^{tree}'
bash scripts/check-release.sh --fresh
```

The combined script prints the verified commit and Git tree when the
checkout is clean at the beginning and end. With manually installed
toolchains set `VTLEAN_BIN` and `POWERGAP_BIN` to the two absolute
`bin` directories. For PowerGap alone run `bash scripts/check.sh --fresh`
inside `powergap/`.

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

The audit looks up 9,427 distinct fully qualified names in a batch.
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
sha256sum lake-manifest.json powergap/lake-manifest.json
```

The first line of output identifies the full set of PowerGap inputs
and its verification scripts. The remaining lines identify the supplied
PDF, source and lock files.

```text
c270812f77222032db938fc8391f56b57b62add4ab9e5677df572bb17f548756  -
5886fe7fafb4c0722059248758cad7a389c7fa37e8994124fb31f4b783de3a25  paper/growth-gap.pdf
bb67f6c9a8bc9237b774081402c4a8cd1185682f3067194ecd2827cc82b8d35a  paper/growth-gap.tex
9a80918f1a3308e91b7b16584667c23df607d67e246a7c5b62b61fd687d45634  lake-manifest.json
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. A rebuilt PDF may differ in metadata or fonts.
The digest above is for the committed PDF.

The [preceding public snapshot](https://github.com/seaneberhard/finitary-gromov-lean/blob/1ac7e05248e886713d75c35ee10bfeb0aad432a6/VERIFICATION.md)
records the verification of the common exponent $22/7$.
