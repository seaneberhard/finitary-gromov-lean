module
/- Adapted from the declaration audit in GrowthGap/Checks.lean by
Anish Gupta, revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5. Apache-2.0. -/
import all PowerGap.Reserve
import all PowerGap.Universe
import all PowerGap.Volume
import all PowerGap.Ascent
import all PowerGap.Baseline
import all PowerGap.Transfer
import all PowerGap.Grid
import all PowerGap.Splice
import all PowerGap.Escape
import all PowerGap.Sections
import all PowerGap.Subquotient
import all PowerGap.Normal
import all PowerGap.Derived
import all PowerGap.Quartic
import all PowerGap.Fee
import all PowerGap.Perm
import all PowerGap.Linear
import all PowerGap.PrimeActions
import all PowerGap.TwoLayers
import Lean

#check BGT.Gap.Power.criterion_squared
#print axioms BGT.Gap.Power.criterion_squared
#check BGT.Gap.Power.growth_squared
#print axioms BGT.Gap.Power.growth_squared
#check BGT.Gap.Power.growth_squared_log_ratio
#print axioms BGT.Gap.Power.growth_squared_log_ratio
#check BGT.Gap.Power.growth_squared_relative
#print axioms BGT.Gap.Power.growth_squared_relative
#check BGT.Gap.Power.image_reserve
#print axioms BGT.Gap.Power.image_reserve
#check BGT.Gap.Power.ascent
#print axioms BGT.Gap.Power.ascent
#check BGT.Gap.Power.ascent_binary
#print axioms BGT.Gap.Power.ascent_binary
#check BGT.Gap.Power.ascent_generated
#print axioms BGT.Gap.Power.ascent_generated
#check BGT.Gap.Power.SeriesCriterion.transfer
#print axioms BGT.Gap.Power.SeriesCriterion.transfer
#check BGT.Gap.Power.growth_from_series
#print axioms BGT.Gap.Power.growth_from_series
#check BGT.Gap.Power.grid_growth
#print axioms BGT.Gap.Power.grid_growth
#check BGT.Gap.Power.growth_short_series
#print axioms BGT.Gap.Power.growth_short_series
#check BGT.Gap.Power.splice
#print axioms BGT.Gap.Power.splice
#check BGT.Gap.Power.rebase
#print axioms BGT.Gap.Power.rebase
#check BGT.Gap.Power.escape_power
#print axioms BGT.Gap.Power.escape_power
#check BGT.Gap.Power.section_powers
#print axioms BGT.Gap.Power.section_powers
#check BGT.Gap.Power.restart_section
#print axioms BGT.Gap.Power.restart_section
#check BGT.Gap.Power.growth_subquotient
#print axioms BGT.Gap.Power.growth_subquotient
#check BGT.Gap.Power.normal_generators
#print axioms BGT.Gap.Power.normal_generators
#check BGT.Gap.Power.commutator_generators
#print axioms BGT.Gap.Power.commutator_generators
#check BGT.Gap.Power.derived_generators
#print axioms BGT.Gap.Power.derived_generators
#check BGT.Gap.Power.finite_down_test
#print axioms BGT.Gap.Power.finite_down_test
#check BGT.Gap.Power.growth_derived
#print axioms BGT.Gap.Power.growth_derived
#check BGT.Gap.Power.soluble_growth
#print axioms BGT.Gap.Power.soluble_growth
#check BGT.Gap.Power.Length.projective_fee
#print axioms BGT.Gap.Power.Length.projective_fee
#check BGT.Gap.Power.Length.action_fee
#print axioms BGT.Gap.Power.Length.action_fee
#check BGT.Gap.Power.Length.reduce_prime
#print axioms BGT.Gap.Power.Length.reduce_prime
#check BGT.Gap.Power.two_layers_at
#print axioms BGT.Gap.Power.two_layers_at

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let files ← (System.FilePath.mk "PowerGap").readDir
  let modules := files.filterMap fun file =>
    match file.fileName.dropSuffix? ".lean" with
    | some stem => some (`PowerGap ++ .mkSimple stem.toString)
    | none => none
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Audit missing module {m}"
  let project := env.header.moduleNames.map fun m => modules.contains m
  let mut checked := 0
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if project[idx.toNat]! then
        if ci.isAxiom then throwError "Project axiom {n}"
        if ci matches .thmInfo _ then
          checked := checked + 1
          for ax in ← collectAxioms n do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{n} depends on {ax}"
  if checked < 28 then throwError "Only {checked} theorems were audited"
  logInfo m!"Checked {checked} theorems in {modules.size} PowerGap modules."
