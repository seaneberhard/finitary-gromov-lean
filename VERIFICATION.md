# Verification of the PowerGap growth bounds

The Lean 4.36.0 build, axiom audit and fresh kernel replay passed on
[commit 51111de2](https://github.com/seaneberhard/finitary-gromov-lean/tree/51111de2d6f8ef0b86afe2b4a637c23cabcffd00).
See the [verification result](#verification-result) and [machine-readable receipt](verification/51111de2.json).

## Independent check

The checked revision adds 37 modules for the common growth bound, eight for
subnormal subgroups and six for normal subgroups. The other two Lean
changes add imports and declarations to the umbrella module and the
audit. The toolchain, dependencies and check scripts match the base commit.

With Git, Bash and elan installed, run the following in a new directory.
The log goes outside the checkout so that the script can identify the
clean commit. Keep the machine awake through the final command.

```bash
set -euo pipefail
git clone --single-branch --branch main https://github.com/seaneberhard/finitary-gromov-lean.git growth-review
cd growth-review
git checkout --detach 51111de2d6f8ef0b86afe2b4a637c23cabcffd00
git rev-parse HEAD 'HEAD^{tree}'
(cd powergap && lake exe cache get)
bash scripts/check-release.sh --fresh > ../growth-replay.log 2>&1
tail -n 8 ../growth-replay.log
```

Please record the commit and tree, exit status, Lean version, and either the
final verification lines or the first error. On a clean checkout a successful
run ends with `Verified commit` and `Verified tree`. The last step,
`lake env leanchecker --fresh -v PowerGap` from `powergap/`, starts from
an empty kernel environment and includes the dependencies. It can be
silent for hours after printing `replaying PowerGap with --fresh`.
A restart can reuse the Lake build. The fresh replay itself starts over.
A successful build and audit alone do not establish that replay succeeded.

**Resources.** Allow ample disk space for a clean build. The project
build directory here occupies about 17 GiB, excluding dependency
checkouts, caches, the Lean toolchain and logs. For planning, 50–60 GiB
of free disk and 32 GiB of RAM give more room than the constrained
verification host. These are estimates. The completed replay took
8 hours 47 minutes 30 seconds, excluding the build and audit.
On Linux check `cat /proc/sys/vm/max_map_count`. If the limit is near
65,530, use the [low-map procedure](#replaying-on-a-machine-with-a-low-memory-map-limit)
below in place of the last two commands. It uses the same Lean checker
and all 34,014 project object parts without changing system settings.

**Common range for the absolute and relative bounds**

$$
0<\alpha\le\lambda=4+10^{-7}.
$$

[Theorem 1.6](paper/growth-gap.pdf#page=4) of the 314-page
[proof](paper/growth-gap.tex) corresponds to
`Growth.BeyondFour.interval` in [BeyondFour](powergap/PowerGap/BeyondFour.lean).
It supplies a single pair of positive coefficients over the whole interval.
`Growth.BeyondFour.endpoint` gives both certificates at $\lambda$.
The [fields of the theorem](powergap/PowerGap/BeyondBounds.lean)
include the relative growth inequalities for real radii $r\ge1$,
with $2r\le R$ in groups that are not virtually nilpotent and
$2r < R\le\Delta$ for nonabelian finite simple groups.
The absolute bounds begin at radius one.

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
specializes the $|A|$ bound to $15/4$. For the full range see
[BeyondFour](powergap/PowerGap/BeyondFour.lean). At $\Delta>2$
`Growth.BeyondFour.relative_diameter` bounds $\log\Delta$ using
$\log(|G|/|A|)$ with exponent $1/\lambda<1/4$.
The [proof guide](powergap/README.md#passing-four) relates the
new sections of the paper to the Lean modules.

## Arbitrary finite groups

The [23-page supplement](paper/finite-groups.pdf)
([TeX](paper/finite-groups.tex)) gives two deductions from the
relative short-series certificate.

* The [subnormal argument](powergap/PowerGap/FiniteSubnormal.lean)
  measures the largest cyclic quotients of subnormal subgroups.
  In [FiniteEndpoint](powergap/PowerGap/FiniteEndpoint.lean),
  `Growth.FiniteGroups.interval` supplies the scaled estimates.
  `Growth.FiniteGroups.anabelian` and `Growth.FiniteGroups.relative_diameter`
  specialize them to anabelian groups. `Growth.FiniteGroups.uniform`
  gives the input for the [criteria for families](powergap/PowerGap/FiniteCriteria.lean).
* The [normal argument](powergap/PowerGap/NormalEndpoint.lean)
  uses just normal subgroups. In `Growth.NormalEndpoint`,
  `interval` gives a common coefficient. Theorems `witness` and
  `inverse` supply the short element in Theorem 15.1 and Corollary 15.2.
  They also apply to infinite groups. Theorems `growth` and
  `relative_diameter` give the local bounds and the diameter estimate
  with the original generating set in the denominator. For a general
  initial radius see `Growth.NormalResults.diameter` in
  [NormalRadii](powergap/PowerGap/NormalRadii.lean).

The [guide](powergap/README.md#finite-groups) lists the fourteen modules.
The examples using $A_5$ and the cyclic shift, the polynomial estimates
in Section 20 and the wreath products in Section 21 have paper proofs only.

## Verification result

On 1 January 2027, the stock Lean 4.36.0 checker completed
`leanchecker --fresh -v PowerGap` with exit status **0**. The kernel
replay ran from 02:11:20 to 10:58:50 UTC. The
[receipt](verification/51111de2.json) records the Git commit and tree,
dependency revisions, input and log digests, and axiom reports for
twelve endpoint declarations.

The 30,955-job Lake build reused cached objects. The build and audit
had passed before a connection interruption stopped an earlier replay.
We checked the audit log and the identity of all 34,014 PowerGap object
parts, then restarted the kernel replay from an empty environment using
the [low-map procedure](#replaying-on-a-machine-with-a-low-memory-map-limit).
We checked the same object parts again after the replay.

The axiom audit covered 570,959 theorems across 11,337 modules.
The umbrella module brings the number of PowerGap modules to 11,338.
The [audit](powergap/scripts/Audit.lean) also reports the types and
axioms of 15,253 individually named declarations, including 539 from
the fourteen finite-group modules. These reports cover all 430 explicitly named
lemmas and theorems in those modules and all 3,625 in the 37 modules for the proof above four. The separate traversal checks
all local declarations, including definitions and private lemmas.
The only axioms reported for the endpoints were `propext`, `Classical.choice` and `Quot.sound`.
The Lake build emitted ten warnings in earlier modules. The declaration audit ran with warnings treated as errors.
The kernel replay includes all imports.
The two PDFs give mathematical proofs. The formal checks concern the
Lean declarations.

## Replaying on a machine with a low memory map limit

The verification machine allows 65,530 memory mappings per process.
We ran the source checks and Lake build from the original check script.
To stay below this limit, we then left the optional PowerGap compiler IR
off the Lean search path for both the audit and the fresh kernel replay.
The commands below use the stock Lean tools. They require every PowerGap
olean file, including the server and private parts, and verify file
identity before the audit, between checks and after replay. All
dependencies stay on their original search paths.

The audit log digest and the inventory of all 34,014 project object parts
were checked before starting replay. The commands below run the two
steps consecutively.
The [Lean importer](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Environment.lean)
loads the module data when no separate IR files are present. The checker
uses Lean's fresh kernel replay, which checks safe, non-partial
declarations starting from an empty environment.

The audit looks up 15,253 distinct fully qualified names in a batch.
For each it retrieves the complete signature and calls Lean's
`collectAxioms`. The raw display used on this machine writes
the type expressions without notation. With `-DstderrAsMessages=false`
it streams each signature and axiom list to standard error. This avoids
buffering the entire list as a single message. To keep a complete log,
redirect both output streams to the same file. The order of the names and
every axiom list are checked. A separate traversal still checks
the dependencies of every local declaration. The audit runs with
warnings treated as errors.
The allocator settings below were used for the audit and kernel
replay on this machine. They can be omitted with more memory.

Use Python 3 and a filesystem that supports hard links. Run from
`powergap/` after installing the pinned toolchain and dependencies.

```sh
set -e
export LC_ALL=C LEAN_NUM_THREADS=1
export MIMALLOC_ALLOW_THP=0 MIMALLOC_PURGE_DECOMMITS=1 MIMALLOC_PURGE_DELAY=8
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
sets display and output options for the audit and changes where the checker finds those files. There is no compiler IR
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
        print("Running lean -DwarningAsError=true -Dpp.fullNames=true -Dpp.raw=true -DstderrAsMessages=false scripts/Audit.lean with every olean part and no project compiler IR", flush=True)
        result = subprocess.run(["lean", "-DwarningAsError=true", "-Dpp.fullNames=true", "-Dpp.raw=true", "-DstderrAsMessages=false", "scripts/Audit.lean"], env=env)
        verify()
        if result.returncode:
            return result.returncode
        print("Completed lean -DwarningAsError=true -Dpp.fullNames=true -Dpp.raw=true -DstderrAsMessages=false scripts/Audit.lean with exit status 0", flush=True)
        print("Running leanchecker --fresh -v PowerGap with every olean part and no project compiler IR", flush=True)
        ret = subprocess.run(["leanchecker", "--fresh", "-v", "PowerGap"], env=env)
        verify()
        return ret.returncode

if __name__ == "__main__":
    sys.exit(main())
PY
```

## Identify the checked files

These SHA-256 digests identify the checked inputs and both papers. Run the
commands from the repository root with Bash and GNU coreutils.

```sh
export LC_ALL=C
sha256sum powergap/lean-toolchain powergap/lakefile.toml powergap/lake-manifest.json powergap/PowerGap.lean powergap/PowerGap/*.lean powergap/scripts/Audit.lean powergap/scripts/check.sh | sha256sum
sha256sum paper/growth-gap.pdf paper/growth-gap.tex paper/finite-groups.pdf paper/finite-groups.tex
sha256sum powergap/lake-manifest.json
```

The first line of output identifies the full set of PowerGap inputs
and its verification scripts. The remaining lines identify the supplied
PDFs, TeX sources and Lake manifest.

```text
af1bc64bea086ff3b482df512de1cb957563fc3dde136aeb4b525cc89ef7bfdb  -
625685f68d0c5dc2d1765f3fd24922c93b4d1edfd6b5dd611ec9703f4ce49997  paper/growth-gap.pdf
2085220de0a2223134e7744c675a58cf46c7ab9c66c0683e28442f361722b1a1  paper/growth-gap.tex
127b86a017fcccc0edc0ab5d22a69019f7a1869d0442148b137fc3c0d744f3db  paper/finite-groups.pdf
72a0e063664d6b656fe382eec904a892d20a5e72b9b84049facca08b8cbfccbe  paper/finite-groups.tex
ebfa8f74332d8b9d7bb7445d23b50c37ffbaaaeb73127dc72fdabea1495fa2b2  powergap/lake-manifest.json
```

To typeset the proof run `latexmk -pdf -no-shell-escape growth-gap.tex`
inside `paper/`. For the supplement use `latexmk -pdf -no-shell-escape finite-groups.tex`.
Rebuilt PDFs may differ in metadata or fonts. The digests above identify
the committed PDFs.

The [preceding theorem checkpoint](https://github.com/seaneberhard/finitary-gromov-lean/blob/0fe185dd6b61c26abff04993e661795bbb35a7a9/VERIFICATION.md)
proves the absolute and relative bounds for each fixed exponent below
four and gives a single rate tending to four.
