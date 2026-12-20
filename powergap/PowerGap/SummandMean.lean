/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationMean

/-! The mean of a family of unit vectors of small diameter has large norm. -/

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


omit [FiniteDimensional ℝ E] in
theorem mean_column (ne : D.Nonempty) (unit : ‖x‖ = 1)
    (close : ∀ U ∈ D, ∀ V ∈ D, ‖U x-V x‖ ≤ 1/2) :
    1/2 ≤ ‖rotMean D x‖ := by
  obtain ⟨Y,y⟩ := ne
  have p : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨Y,y⟩
  have l : ‖rotMean D x-Y x‖ ≤ 1/2 := by
    have a := sum_le_sum (s := D) (fun U u => close U u Y y)
    have b := (norm_sum_le D (fun U : Rot E => U x-Y x)).trans a
    rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ] at b
    have c := mul_le_mul_of_nonneg_left b (inv_nonneg.mpr p.le)
    rw [← mul_assoc,inv_mul_cancel₀ p.ne',one_mul,
      ← Real.norm_of_nonneg (inv_nonneg.mpr p.le),← norm_smul,smul_sub,
      smul_smul,inv_mul_cancel₀ p.ne',one_smul] at c
    simpa only [rotMean,smul_apply,_root_.sum_apply,op_apply] using c
  have h := norm_le_norm_sub_add (Y x) (rotMean D x)
  rw [Y.norm_map,unit,norm_sub_rev] at h
  linarith only [h,l]

end Sketch
end BGT.Gap.Power.Rotations
