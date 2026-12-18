/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RepeatedSlots

/-! A bound for the sum of all singleton marginal operators, using the third power only. -/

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

omit [FiniteDimensional ℝ E] in
theorem repeated_triples (p : PosFamily A θ)
    (pd : 0 ≤ δ) (cp : 0 ≤ c) (one : ‖x‖ = 1) (e : (∑ i, A i) x = c • x)
    (top : ‖∑ i, A i‖ ≤ c)
    (distinct : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⟪A i x,A j (A k x)⟫ ≤ δ) :
    c^3 ≤ 3*θ*c^2+(Fintype.card I:ℝ)^3*δ := by
  classical
  have same (i) : 0 ≤ ⟪A i x,A i (A i x)⟫ := by
    rw [real_inner_comm]
    exact (p i).2.1 _
  rw [← sum_third A one e]
  refine (cubic_split _ pd same distinct).trans (add_le_add_left ?_ _)
  have energy := mul_le_mul_of_nonneg_left (p.energy one e) cp
  rw [mul_sum] at energy
  have a : ∑ i, ∑ k, ⟪A i x,A i (A k x)⟫ ≤ c*(θ*c) := by
    simpa only [← inner_sum,← map_sum,← sum_apply,e,map_smul,real_inner_smul_right,
      real_inner_self_eq_norm_sq] using energy
  have b : ∑ i, ∑ j, ⟪A i x,A j (A i x)⟫ ≤ c*(θ*c) := by
    refine le_trans (sum_le_sum fun i _ => ?_) energy
    rw [← inner_sum,← sum_apply]
    refine (real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (((∑ i, A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right top (norm_nonneg _)))
      (norm_nonneg _)).trans_eq ?_
    ring
  have g : ∑ i, ∑ j, ⟪A i x,A j (A j x)⟫ ≤ c*(θ*c) := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun i _ => ?_) energy
    rw [← sum_inner,← sum_apply,e,real_inner_smul_left]
    have d : ⟪x,A i (A i x)⟫ = ⟪A i x,A i x⟫ := ((p i).1 x (A i x)).symm
    rw [d,real_inner_self_eq_norm_sq]
  linarith only [a,b,g]

theorem triple_sum_bound (p : PosFamily A θ)
    (tt : 0 ≤ θ) (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^3*δ ≤ c^3)
    (distinct : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x, ‖x‖ = 1 →
      ⟪A i x,A j (A k x)⟫ ≤ δ) :
    ‖∑ i, A i‖ ≤ 3*θ+c := by
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  have b := repeated_triples p pd (norm_nonneg _) one e le_rfl
    (fun i j k a b d => distinct i j k a b d x one)
  let q := ‖∑ i, A i‖
  have qc : c < q := lt_of_le_of_lt (by linarith only [tt] : c ≤ 3*θ+c) h
  have f := mul_lt_mul_of_pos_right h (pow_pos (extra.trans_lt qc) 2)
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ extra qc.le 2) extra
  change q^3 ≤ _ at b
  change (3*θ+c)*q^2 < q*q^2 at f
  change c*c^2 ≤ c*q^2 at g
  unfold q at b f g
  linarith only [b,f,g,fit]

end Sketch
end BGT.Gap.Power.Rotations
