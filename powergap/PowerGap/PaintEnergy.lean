/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaintVariance

/-! Choose one coloring for which all five partial sums act almost by the same scalar on the chosen vector. -/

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
theorem paint_good (A : I → E →L[ℝ] E) (p : 0 ≤ c) (sz : ∀ i, (S i).card = h)
    (e : (∑ i, A i) x = c • x)
    (b : ∑ i, ∑ j, paintCov (S i) (S j)*⟪A i x,A j x⟫ ≤ θ*c)
    (large : 10^20*θ ≤ c) :
    ∃ f : J → Fin 5, ∀ a : Fin 5,
      ‖(∑ i ∈ colorCell S a f, A i) x-(paintMean h*c) • x‖ ≤ c/10^9 := by
  let err (a : Fin 5) (f : J → Fin 5) :=
    ‖(∑ i ∈ colorCell S a f, A i) x-(paintMean h*c) • x‖^2
  have each (a : Fin 5) : univ.expect (err a) ≤ θ*c := by
    have m := paint_variance a (fun i => A i x) sz
    simp only [← sum_apply,e,smul_smul] at m
    exact m.le.trans b
  obtain ⟨f,a⟩ := mean_witness (fun f => ∑ i, err i f)
  rw [expect_sum_comm] at a
  have z := a.trans (sum_le_sum (s := univ) fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  refine ⟨f,fun i => le_of_sq_le_sq ?_ (by positivity)⟩
  refine (single_le_sum (f := fun b => err b f) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (z.trans ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right large p,sq_nonneg c]

omit [FiniteDimensional ℝ E] in
theorem paint_single [DecidableEq I] (p : PosFamily A θ)
    (one : ‖x‖ = 1) (e : (∑ i, A i) x = c • x) :
    ∑ i, ∑ j, paintCov ({i} : Finset I) {j}*⟪A i x,A j x⟫ ≤ θ*c := by
  refine le_trans (sum_le_sum fun i _ => ?_) (p.energy one e)
  rw [sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (paint_bounds _ _).2
  · intro j _ ne
    rw [paint_zero (disjoint_singleton.mpr (Ne.symm ne)),zero_mul]
  simp

end Sketch
end BGT.Gap.Power.Rotations
