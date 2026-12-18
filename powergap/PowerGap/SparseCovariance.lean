/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ClassBound
public import PowerGap.SparseSum

/-! The coloring variance separates one common slot from all larger intersections. -/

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

variable [DecidableEq I]

omit [FiniteDimensional ℝ E] [Fintype J] in
theorem sparse_cov (p : PosFamily A 1) (N M : I → Finset I) {r u : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (small : ∀ i, (M i).card ≤ u) (rev : ∀ i j, j ∈ M i ↔ i ∈ M j)
    (tp : 0 ≤ θ) (one : ‖x‖ = 1) (e : (∑ i, A i) x = c • x)
    (mid : ∀ i j, j ∈ N i → j ∉ M i →
      2*⟪A i x,A j x⟫ ≤ θ*(⟪A i x,x⟫+⟪A j x,x⟫))
    (far : ∀ i j, j ∉ N i → Disjoint (S i) (S j)) :
    ∑ i, ∑ j, paintCov (S i) (S j)*⟪A i x,A j x⟫ ≤ (↑u+θ*r)*c := by
  have weight (i j : I) {b : ℝ} (bp : 0 ≤ b) (h : 2*⟪A i x,A j x⟫ ≤ b) :
      2*(paintCov (S i) (S j)*⟪A i x,A j x⟫) ≤ b := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h (paint_bounds _ _).1).trans
      (mul_le_of_le_one_left bp (paint_bounds _ _).2)
  have z := overlap_classes N M card sym small rev (fun i => ⟪A i x,x⟫) (fun i => (p i).2.1 x)
    (fun i j => paintCov (S i) (S j)*⟪A i x,A j x⟫) (le_refl 0) tp
    (fun i j => by
      refine weight i j (add_nonneg ((p i).2.1 x) ((p j).2.1 x)) ?_
      have a := norm_sub_sq_real (A i x) (A j x)
      have b := (p i).2.2 x
      have d := (p j).2.2 x
      linarith only [a,b,d,sq_nonneg ‖A i x-A j x‖])
    (fun i j y n => weight i j (mul_nonneg tp (add_nonneg ((p i).2.1 x) ((p j).2.1 x)))
      (mid i j y n))
    (fun i j y => by rw [paint_zero (far i j y),zero_mul])
  rw [← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,one,
    one_pow,mul_one,mul_zero,add_zero] at z
  exact z

end Sketch
end BGT.Gap.Power.Rotations
