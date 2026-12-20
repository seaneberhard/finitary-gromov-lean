/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairMarginal

/-! Mass of the upper spectrum controls its whole contribution to the sum of squares. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 25000000

variable {B L : Type} [Fintype B] [Fintype L]
  {b : OrthonormalBasis L ℝ (E ⊗[ℝ] E)} {a : L → ℝ} {z : B → (E ⊗[ℝ] E)}
  {u : Finset L}

theorem harmonic_row (d : Diagonal b (mat (raw z)) a) (kill : ∀ y, PairHarmonic J K (z y))
    {i : L} (p : 0 < a i) : PairHarmonic J K (b i) := by
  intro w x y v
  apply (mul_eq_zero.mp (show a i* _ = (0:ℝ) from ?_)).resolve_left p.ne'
  let M := vec (((w • (1:E →L[ℝ] E) + x • J) + y • K) + v • (J*K))
  refine (real_inner_smul_right M (b i) (a i)).symm.trans ?_
  rw [← d.eval,raw_at,inner_sum]
  exact sum_eq_zero fun j _ => by
    rw [real_inner_smul_right M (z j),show ⟪M,z j⟫ = 0 from kill j w x y v,mul_zero]

theorem pair_trace_bound (d : Diagonal b (mat (raw z)) a) (kill : ∀ y, PairHarmonic J K (z y))
    (nn : ∀ i, 0 ≤ a i)
    (h : ∀ Y ∈ axis b u, ‖Y‖ = 1 → PairHarmonic J K Y → 1/16 ≤ ‖firstOp Q.starProjection Y‖) :
    ∑ i ∈ u, a i ≤ 256*∑ y, ‖firstOp Q.starProjection (z y)‖^2 := by
  rw [← sum_rows d,mul_sum]
  refine le_trans (b := ∑ i ∈ u, 256*(a i*‖firstOp Q.starProjection (b i)‖^2))
    (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (nn _) (sq_nonneg _))))
  rcases (nn i).eq_or_lt with v|v
  · rw [← v,zero_mul,mul_zero]
  have m := h (b i) (subset_span ⟨(⟨i,hi⟩:u),rfl⟩) (b.orthonormal.norm_eq_one i) (harmonic_row d kill v)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) m 2) v.le]

theorem upper_squares (d : Diagonal b (mat (raw z)) a) (nn : ∀ i, 0 ≤ a i)
    {θ w : ℝ} (p : 0 ≤ θ) (tr : ∑ i, a i ≤ 1)
    (low : ∀ i ∉ u, a i ≤ θ) (pay : ∑ i ∈ u, a i ≤ w) :
    ‖raw z‖^2 ≤ w^2 + θ := by
  classical
  rw [pair_norm b]
  have eq (i) : ‖mat (raw z) (b i)‖^2 = a i^2 := by
    rw [d.eval,norm_smul,Real.norm_of_nonneg (nn _),b.orthonormal.norm_eq_one,mul_one]
  simp only [eq]
  rw [← sum_add_sum_compl u]
  apply add_le_add
  · have v : 0 ≤ ∑ i ∈ u, a i := sum_nonneg (fun _ _ => nn _)
    refine le_trans ?_ (pow_le_pow_left₀ v pay 2)
    rw [sq (∑ i ∈ u, a i),sum_mul]
    exact sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => nn j) hi) (nn _)
  · refine le_trans ?_ (mul_le_of_le_one_right p tr)
    rw [mul_sum]
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg p (nn _)))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (low _ (mem_compl.mp hi)) (nn _)

end Sketch
end BGT.Gap.Power.Rotations
