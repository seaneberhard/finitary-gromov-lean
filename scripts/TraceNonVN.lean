import Vtlean

/-!
# Proof provenance audit

Follow constants in the types and values of reachable declarations,
including opaque values, inductive types and their constructors. Only
local Vtlean declarations are expanded. The upstream packages cannot
refer back to this project. This audit is independent of module import
lists and complements the kernel and axiom checks.
-/

open Lean
namespace ProofProvenance

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some m := env.getModuleFor? n | return
  unless (`Vtlean).isPrefixOf m do return
  modify fun s => s.insert n
  let some ci := env.toKernelEnv.find? n | return
  for c in ci.getUsedConstantsAsSet do
    visit env c

run_cmd do
  let env ← getEnv
  let root := ``Vtlean.NonVN.nonVN_growth
  let deps := ((visit env root).run {}).2
  let mut old : NameSet := {}
  let mut modules : NameSet := {}
  let mut oldModules : NameSet := {}
  for d in deps do
    let some m := env.getModuleFor? d | throwError "No module found for {d}"
    modules := modules.insert m
    unless (`Vtlean.NonVN).isPrefixOf m do
      old := old.insert d
      oldModules := oldModules.insert m
  logInfo m!"{root} uses {deps.toArray.size} local declarations (including itself) from {modules.toArray.size} modules."
  logInfo m!"This includes {old.toArray.size} declarations from {oldModules.toArray.size} original Vtlean modules."
  for m in oldModules.toArray.qsort Name.lt do
    let basis := old.toArray.filter fun n => env.getModuleFor? n == some m
    logInfo m!"{m}  {basis.size}"
  for d in #[``Vtlean.chiSq_cauchySchwarz_bound, ``Vtlean.sum_mul_log_div_nonneg,
      ``Vtlean.harmonic_shifted_ge_log_diff, ``Vtlean.VTGraph.hasCarneVaropoulosBound,
      ``Vtlean.NonVN.Info.Process.endpoint_packing, ``Vtlean.NonVN.word_reduction,
      ``Vtlean.NonVN.Extension.cyclic_extension] do
    unless deps.contains d do throwError "Expected {d} to be used by {root}."
    logInfo m!"Used  {d}"
  for d in #[``Vtlean.NonVN.CyclicExtension, ``Vtlean.NonVN.nonVN_growth_of_cyclic,
      ``Vtlean.NonVN.nonVN_growth_of_reduction_and_cyclic] do
    if deps.contains d then throwError "Unexpected dependency on {d}."
    logInfo m!"Excluded  {d}"

end ProofProvenance
