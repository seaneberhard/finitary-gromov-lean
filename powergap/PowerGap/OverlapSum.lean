/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PositiveSum

/-! A separate quadratic estimate for marginal operators whose index sets can meet. Only the maximum number of neighbors is charged. -/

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

theorem nearby_total (N : I → Finset I) {r : ℕ} (card : ∀ i, (N i).card ≤ r)
    (g : I → ℝ) (gp : ∀ i, 0 ≤ g i) :
    ∑ i, ∑ j, (if j ∈ N i then g i else 0) ≤ (r:ℝ)*∑ i, g i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card i) (gp i)

theorem overlap_sum (N : I → Finset I) {r : ℕ} (card : ∀ i, (N i).card ≤ r)
    (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (g : I → ℝ) (gp : ∀ i, 0 ≤ g i) (f : I → I → ℝ) (pd : 0 ≤ δ)
    (near : ∀ i j, 2*f i j ≤ g i+g j) (far : ∀ i j, j ∉ N i → f i j ≤ δ) :
    ∑ i, ∑ j, f i j ≤ r*(∑ i, g i)+(Fintype.card I:ℝ)^2*δ := by
  have a (i j : I) : 2*f i j ≤
      (if j ∈ N i then g i else 0)+(if i ∈ N j then g j else 0)+2*δ := by
    by_cases h : j ∈ N i
    · simp only [ite_eq_left h,ite_eq_left ((sym i j).mp h)]
      linarith only [near i j,pd]
    simp only [ite_eq_right h,ite_eq_right (mt (sym i j).mpr h)]
    linarith only [far i j h]
  have z := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => a i j
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at z
  have b := nearby_total N card g gp
  have d : ∑ i, ∑ j, (if i ∈ N j then g j else 0) ≤ (r:ℝ)*∑ j, g j := by
    rw [sum_comm]; exact b
  linarith only [z,b,d]

theorem overlap_sum_bound (p : PosFamily A 1) (N : I → Finset I) {r : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (pd : 0 ≤ δ) (extra : 0 ≤ c)
    (fit : (Fintype.card I:ℝ)^2*δ ≤ c^2)
    (far : ∀ i j, j ∉ N i → ∀ x, ‖x‖ = 1 → ⟪A i x,A j x⟫ ≤ δ) :
    ‖∑ i, A i‖ ≤ (r:ℝ)+c := by
  by_contra! h
  obtain ⟨x,one,e⟩ := p.attain h (by positivity)
  have z := overlap_sum N card sym (fun i => ‖A i x‖^2) (fun _ => sq_nonneg _)
    (fun i j => ⟪A i x,A j x⟫) pd
    (fun i j => by
      have a := norm_sub_sq_real (A i x) (A j x)
      linarith only [a,sq_nonneg ‖A i x-A j x‖]) (fun i j y => far i j y x one)
  have eq : ∑ i, ∑ j, ⟪A i x,A j x⟫ = ‖∑ i, A i‖^2 := by
    simp only [← inner_sum,← sum_inner,← sum_apply]
    rw [e,real_inner_self_eq_norm_sq,norm_smul,one,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  rw [eq] at z
  have m := mul_le_mul_of_nonneg_left (p.energy one e) (Nat.cast_nonneg (α := ℝ) r)
  have qc := lt_of_le_of_lt (by simp : c ≤ (r:ℝ)+c) h
  have f := mul_lt_mul_of_pos_right h (extra.trans_lt qc)
  have g := mul_le_mul_of_nonneg_left qc.le extra
  linarith only [z,m,fit,f,g]

end Sketch
end BGT.Gap.Power.Rotations
