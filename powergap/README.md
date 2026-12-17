# PowerGap

[Main.lean](PowerGap/Main.lean) proves `certified_two` and
`certified_range`. The largest certified logarithmic exponent is
$\alpha=2$. For each $0<\alpha\le2$ the theorem supplies the same
$10^{-223}$ coefficient for the short series and both growth estimates.
All declarations here are in `BGT.Gap.Power`.

## Proof map

| File | Main declarations | Purpose |
| --- | --- | --- |
| [Main](PowerGap/Main.lean) | `Certificate`, `certified_range`, `Certificate.diameter` | Uniform statements and the diameter implication for any certified exponent |
| [Witness](PowerGap/Witness.lean) | `SeriesAt`, `StepAt`, `SeriesAt.simple` | A series from the trivial subgroup and its collapse in a simple group |
| [Common](PowerGap/Common.lean) | `Common.series`, `Common.virtual` | Transport to any universe and the general ascent |
| [LogSquare](PowerGap/LogSquare.lean) | `common_square`, `short_series_squared` | Apply the discrete chain theorem at the shorter radius |
| [Ascent](PowerGap/Ascent.lean) | `ascent_binary` | Ascend a short series using the radius budget for cyclic extensions |
| [Metric](PowerGap/Metric.lean) | `walk_of_ball`, `diam_of_cover` | Relate the symmetrized word balls to the undirected Cayley graph |
| [Both](PowerGap/Both.lean) | `group_square`, `simple_square`, `simple_diameter` | The two growth conclusions at the endpoint and the explicit diameter bound |

The short-series step uses `Squared.Small.series` from
[Gupta's SquareRun.lean](https://github.com/agupta/math/blob/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean/GrowthGap/SquareRun.lean).
For work on the exponent, [Model](PowerGap/Model.lean) proves a
[low-rank approximation from one ball](NOTES.md#low-rank-approximation-from-a-single-ball).
[Notes and source credits](NOTES.md) give details and related results.

## Reproduction

Starting from the repository root with Git and elan installed, run

```sh
cd powergap
bash scripts/check.sh
```

The script runs `lake build PowerGap`, checks every module is present,
prints the selected theorem types and axiom dependencies and audits all
local theorems for nonstandard axioms. The allowed ones are
`propext`, `Classical.choice` and `Quot.sound`. An optional full replay
of the imported library in Lean’s kernel is available with
`bash scripts/check.sh --fresh`. It may take substantially longer.
Keep [lake-manifest.json](lake-manifest.json) unchanged. A first build needs
network access for the pinned Git sources and may require substantial
time and disk space. The root-level `lake build` checks Vtlean separately.

[Verification](../VERIFICATION.md) records the tested release candidates.

## Dependencies

This project uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake configuration](lakefile.toml)
imports [Gupta’s GrowthGap library](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean)
at commit `2e68fdef246ac4b50fc6c8b9e72a158409d532f5`.
The files in this subproject use the [Apache 2.0 license](LICENSE).
