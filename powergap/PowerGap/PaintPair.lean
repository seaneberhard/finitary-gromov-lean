/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaintEnergy
public import PowerGap.MeetingPairs

/-! Distinct pairs sharing a slot pay only the square root of the norm bound for that slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] in
theorem paint_pairs {B : SlotPair J → E →L[ℝ] E} (p : PosFamily B 1)
    (one : ‖x‖ = 1) (e : (∑ i, B i) x = c • x) (tp : 0 ≤ θ)
    (near : ∀ i j, j ∈ meets i → i ≠ j → ∀ y,
      2*⟪B i y,B j y⟫ ≤ θ*(⟪B i y,y⟫+⟪B j y,y⟫)) :
    ∑ i, ∑ j, paintCov i.val j.val*⟪B i x,B j x⟫ ≤
      (1+θ*(2*(Fintype.card J:ℝ)))*c := by
  have z := partial_overlap meets meets_count meets_sym
    (fun i => ⟪B i x,x⟫) (fun i => (p i).2.1 x)
    (fun i j => paintCov i.val j.val*⟪B i x,B j x⟫) (le_refl 0) tp
    (fun i => by
      rw [real_inner_self_eq_norm_sq]
      exact (mul_le_of_le_one_left (sq_nonneg _) (paint_bounds _ _).2).trans
        (by simpa only [one_mul] using (p i).2.2 x))
    (fun i j h n => by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (near i j h n x) (paint_bounds _ _).1).trans
        (mul_le_of_le_one_left (mul_nonneg tp (add_nonneg ((p i).2.1 x) ((p j).2.1 x)))
          (paint_bounds _ _).2))
    (fun i j h => by rw [paint_zero (far_disjoint h),zero_mul])
  rw [← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,one,
    one_pow,mul_one,mul_zero,add_zero,Nat.cast_mul,Nat.cast_ofNat] at z
  exact z

end Sketch
end BGT.Gap.Power.Rotations
