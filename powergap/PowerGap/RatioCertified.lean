/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioExact
public import PowerGap.RatioComplete

/-! Unconditional relative growth at the rational endpoint and below it, including the local-order and power-rank conclusions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

universe u

theorem exists_complete : ∃ c > 0, Complete endpoint c := by
  obtain ⟨c,cp,event⟩ := relative_series
  obtain ⟨d,dp,full⟩ := full_of_uniform (by linarith only [endpoint_gt]) cp event
  exact full.complete (by norm_num [endpoint]) (by norm_num [endpoint]) dp

/-- Chosen before the marking, the group universe, and the exponent. -/
def relativeCoefficient : ℝ := Classical.choose exists_complete

theorem coefficient_spec : 0 < relativeCoefficient ∧ Complete endpoint relativeCoefficient :=
  Classical.choose_spec exists_complete

theorem certified_upto {β : ℝ} (bp : 0 < β) (le : β ≤ endpoint) :
    CompleteCertificate.{u} β relativeCoefficient :=
  Complete.certificate coefficient_spec.2 coefficient_spec.1 bp le

end BGT.Gap.Power.Ratio
