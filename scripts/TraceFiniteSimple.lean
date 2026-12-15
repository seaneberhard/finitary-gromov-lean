import Vtlean

/-!
# Finite simple group proof provenance

Follow constants in the types and values of reachable declarations,
including opaque values, inductive types and their constructors. Only
local Vtlean declarations are expanded. The upstream packages cannot
refer back to this project. This audit is independent of module import
lists and complements the kernel and axiom checks.
-/

open Lean
namespace SimpleProofAudit

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some m := env.getModuleFor? n | return
  modify fun s => s.insert n
  unless (`Vtlean).isPrefixOf m do return
  let some ci := env.toKernelEnv.find? n | return
  for c in ci.getUsedConstantsAsSet do
    visit env c

run_cmd do
  let env ← getEnv
  let root := ``Vtlean.FiniteSimple.growth_and_diameter
  let deps := ((visit env root).run {}).2
  let mut names : NameSet := {}
  let mut modules : NameSet := {}
  for d in deps do
    let some m := env.getModuleFor? d | continue
    if (`Vtlean).isPrefixOf m then
      names := names.insert d
      modules := modules.insert m
  logInfo m!"{root} reaches {names.toArray.size} local declarations including itself, in {modules.toArray.size} project modules."
  for d in #[``IsSimpleGroup, ``Subgroup.Normal.eq_bot_or_eq_top,
      ``SimpleGraph.diam, ``SimpleGraph.mulCayley,
      ``Vtlean.FiniteSimple.series_covers, ``Vtlean.FiniteSimple.diam_le_iff,
      ``Vtlean.FiniteSimple.card_at_diam, ``Vtlean.FiniteSimple.diameter_squared,
      ``Vtlean.NonVN.uniform_series, ``Vtlean.NonVN.word_reduction,
      ``Vtlean.NonVN.Info.Process.endpoint_packing,
      ``Vtlean.VTGraph.hasCarneVaropoulosBound] do
    unless deps.contains d do throwError "Expected {d} in the proof of {root}."
    logInfo m!"Used  {d}"
  for d in #[``Group.IsVirtuallyNilpotent, ``Vtlean.NonVN.nonVN_growth,
      ``Vtlean.NonVN.growth_at, ``Vtlean.NonVN.virtually_nilpotent_of_small_ball,
      ``Vtlean.NonVN.CyclicExtension, ``Vtlean.NonVN.Extension.cyclic_extension,
      ``Vtlean.NonVN.Series.ascend_uniform] do
    if deps.contains d then throwError "Unexpected dependency on {d}."
    logInfo m!"Excluded  {d}"

end SimpleProofAudit
