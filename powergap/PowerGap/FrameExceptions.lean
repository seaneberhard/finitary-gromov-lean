/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FlatMean

/-! Very few basis vectors can have a large displacement by the averaging operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

def badVectors (b : OrthonormalBasis A ℝ E) (X : E →L[ℝ] E) :=
  univ.filter fun i => 1/2 ≤ ‖(X-1) (b i)‖

theorem frame_basis [Nontrivial E] (b : OrthonormalBasis A ℝ E) (Y : E →L[ℝ] E) :
    (∑ i, ‖Y (b i)‖^2) = dR E * ‖frame Y‖^2 := by
  rw [← vec_scale,vec_square,realTr_basis b]
  apply sum_congr rfl
  intro i _
  change _ = ⟪adjoint Y (Y (b i)),b i⟫
  rw [adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem badVectors_count [Nontrivial E] (b : OrthonormalBasis A ℝ E) (X : E →L[ℝ] E) :
    ((badVectors b X).card:ℝ) ≤ 4*dR E*‖frame (X-1)‖^2 := by
  rw [mul_assoc,← frame_basis b]
  have h : ∑ _ ∈ badVectors b X, (1:ℝ)/4 ≤ ∑ i, ‖(X-1) (b i)‖^2 := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sq_nonneg _)
    intro i hi
    have u := (mem_filter.mp hi).2
    nlinarith only [u]
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem flat_bad [Nontrivial E] (p : FlatMean V J H ε u X) (b : OrthonormalBasis A ℝ E) :
    ((badVectors b X).card:ℝ) ≤ 3000 * (dR E*ε^2) := by
  refine (badVectors_count b X).trans ?_
  have a := pow_le_pow_left₀ (norm_nonneg _) p.close 2
  have v := mul_le_mul_of_nonneg_left a (dR_nonneg E)
  linarith only [v,mul_nonneg (dR_nonneg E) (sq_nonneg ε)]

omit [FiniteDimensional ℝ E] in
theorem good_axis {i : A} (good : i ∉ badVectors b X) :
    1/2 ≤ ⟪X (b i), b i⟫ := by
  have h : ‖(X-1) (b i)‖ < 1/2 := by
    exact lt_of_not_ge (fun l => good (mem_filter.mpr ⟨mem_univ i,l⟩))
  have e := real_inner_le_norm (b i) (b i-X (b i))
  rw [norm_sub_rev,inner_sub_right,real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one,one_mul,one_pow,real_inner_comm] at e
  change ‖X (b i) - b i‖ < 1/2 at h
  linarith only [e,h]

end Sketch
end BGT.Gap.Power.Rotations
