/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkCompare
public import PowerGap.BulkLens

/-! The doubled phase sum on two complementary subspaces is controlled by one trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {Y₀ : Rot P} {Y₁ : Rot Pᗮ}

theorem trace_sum (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (q : ‖v‖ ≤ 1) (cost : (m:ℝ)^2*ε ≤ 1) :
    tracePart m Y₀ v + tracePart m Y₁ v ≤ tracePart m U v + dR E := by
  have z : ∀ i ∈ range m, i+1 ≤ m := fun i h => mem_range.mp h
  have h := sum_le_sum (fun i hi => trace_moment a b p q (z i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [mul_left_comm,← mul_assoc (↑m:ℝ),← sq]
  exact mul_le_of_le_one_right (dR_nonneg _) cost

theorem paired_mass [Nontrivial E] (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (q : ‖v‖ ≤ 1) (cost : (m:ℝ)^2*ε ≤ 1) :
    (∑ i, Bulk.lens m (doubled Y₀ i * v)) + (∑ i, Bulk.lens m (doubled Y₁ i * v)) ≤
       8*dR E + 4*dR E*Bulk.excess (Disc.signal m U v) := by
  have h := trace_sum a b p q cost
  rw [tracePart_real m U v] at h
  have z : (Disc.signal m U v).re-1 ≤ Bulk.excess (Disc.signal m U v) := le_max_left _ _
  have f := mul_le_mul_of_nonneg_left z (dR_nonneg E)
  have e := mul_nonneg (dR_nonneg E) (Bulk.excess_nonneg (Disc.signal m U v))
  rw [lens_total,lens_total]
  linarith only [dimensions P,h,f,e,dR_nonneg E]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
