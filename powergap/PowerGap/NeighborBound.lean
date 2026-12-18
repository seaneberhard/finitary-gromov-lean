/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PartialOverlap

/-! A bound on the sum of positive operators with separate estimates for coincident, meeting and disjoint indices. -/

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

variable [DecidableEq I]

theorem neighbor_bound (p : PosFamily A 1) (N : I → Finset I) {r : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^2*δ ≤ c^2) (tp : 0 ≤ θ)
    (near : ∀ i j, j ∈ N i → i ≠ j → ∀ x,
      2*⟪A i x,A j x⟫ ≤ θ*(⟪A i x,x⟫+⟪A j x,x⟫))
    (far : ∀ i j, j ∉ N i → ∀ x, ‖x‖ = 1 → ⟪A i x,A j x⟫ ≤ δ) :
    ‖∑ i, A i‖ ≤ 1+θ*r+c := by
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  have z := partial_overlap N card sym (fun i => ⟪A i x,x⟫) (fun i => (p i).2.1 x)
    (fun i j => ⟪A i x,A j x⟫) pd tp
    (fun i => by rw [real_inner_self_eq_norm_sq]; simpa only [one_mul] using (p i).2.2 x)
    (fun i j y n => near i j y n x) (fun i j y => far i j y x one)
  have eq : ∑ i, ∑ j, ⟪A i x,A j x⟫ = ‖∑ i, A i‖^2 := by
    simp only [← inner_sum,← sum_inner,← sum_apply]
    rw [e,real_inner_self_eq_norm_sq,norm_smul,one,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  rw [eq,← sum_inner,← sum_apply,e,real_inner_smul_left,real_inner_self_eq_norm_sq,one,
    one_pow,mul_one] at z
  have qc := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) h
  have f := mul_lt_mul_of_pos_right h (extra.trans_lt qc)
  have g := mul_le_mul_of_nonneg_left qc.le extra
  linarith only [z,fit,f,g]

end Sketch
end BGT.Gap.Power.Rotations
