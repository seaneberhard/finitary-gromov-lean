/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Select

/-! A simultaneous test with an allowance for exceptional translations. Repeating the quadratic tests over the large indexing set keeps their effective cost linear in the relative volume. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks BGT.Gap.Power.Test BGT.Gap.Power.Test.Potential

variable {ι I J : Type} [Fintype ι] [DecidableEq ι] {M a C B L : ℝ} {k : ℕ}

omit [DecidableEq ι] in
theorem neg_direction (v : ι → ℝ) : (-v) ⬝ᵥ (-v) = v ⬝ᵥ v := by
  rw [neg_dotProduct,dotProduct_neg,neg_neg]

theorem double_loss (v x : ι → ℝ) (unit : v ⬝ᵥ v ≤ 1) :
    exp |v ⬝ᵥ x| + ((linear v).op x + (linear (-v)).op x) ≤ 20 := by
  have u : (-v) ⬝ᵥ (-v) ≤ 1 := (neg_direction _).trans_le unit
  have t := linear_bound v x unit
  have s := linear_bound _ x u
  rcases le_or_gt |v ⬝ᵥ x| 2 with h|h
  · have e : exp 2 ≤ 16 := by
      have l : exp (1/2) ≤ 2 := by
        have b := Real.add_one_le_exp (-(1/2))
        rw [Real.exp_neg] at b
        have y : 1/2 ≤ (exp (1/2))⁻¹ := by linarith
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at y
        norm_num at y
        exact y
      rw [show (2:ℝ) = (4:ℕ)*(1/2:ℝ) by norm_num,exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le l 4).trans (by norm_num)
    linarith only [t,s,(exp_le_exp.mpr h).trans e]
  rcases le_total 0 (v ⬝ᵥ x) with a|a
  · rw [abs_of_nonneg a] at h ⊢
    linarith only [s,linear_drop v x unit h.le]
  rw [abs_of_nonpos a,← neg_dotProduct] at h ⊢
  linarith only [t,linear_drop _ x u h.le]

def Penalty (v x : ι → ℝ) := exp |direction v ⬝ᵥ x|

theorem loss (v x : ι → ℝ) : Penalty v x +
    ((linear (direction v)).add (linear (-direction v))).op x ≤ 20 := by
  rw [op_add]
  apply double_loss
  rw [dot_self]
  exact (pow_le_pow_left₀ (len_nn _) (len_dir _) 2).trans (by norm_num)

omit [DecidableEq ι] in
theorem penalty_nonneg (v x : ι → ℝ) : 0 ≤ Penalty v x :=
  (Real.exp_pos _).le

theorem test_budget (s : Finset I) (u : Finset J)
    (v : I → ι → ℝ) (Q : J → Potential ι)
    (spread : ∀ j ∈ u, (Q j).Spread k M) (ha : 0 < a) (mp : 0 < M)
    (fit : M*a ≤ 1) (kp : 1 ≤ k)
    (charge : 2 * (Fintype.card ι:ℝ) + 20*s.card + (u.card:ℝ)^2*((k:ℝ)*M^(k+1)) ≤ B) :
    ∃ x : ι → ℝ, (∑ i ∈ s, Penalty (v i) x) ≤ B ∧
      ∀ U ⊆ u, B < (u.card:ℝ)*U.card*((2*a)^(k+1))⁻¹ → ∃ j ∈ U, a < (Q j).f x := by
  let F := fun i => (linear (direction (v i))).add (linear (-direction (v i)))
  let H := fun j => (Q j).reciprocal k a ha
  let K := (k:ℝ)*M^(k+1)
  obtain ⟨x,h⟩ := ((total s F).add (total u (fun _ => total u H))).exists_good
  simp only [op_add,op_total,sum_const,nsmul_eq_mul] at h
  have low : (∑ i ∈ s, Penalty (v i) x) + ∑ i ∈ s, (F i).op x ≤ 20*s.card := by
    rw [← sum_add_distrib,mul_comm]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := s) fun i _ => loss (v i) x)
  let f := fun j => K - (H j).op x
  have nn (j : J) (hj : j ∈ u) : 0 ≤ f j :=
    sub_nonneg.mpr ((spread j hj).bound ha mp x)
  have full : (∑ i ∈ s, Penalty (v i) x) + u.card*(∑ j ∈ u, f j) ≤ B := by
    unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold K
    linarith only [h,low,charge]
  refine ⟨x,(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg nn))).trans full,?_⟩
  intro U sub big
  by_contra! bad
  have below (j) (hj : j ∈ U) : ((2*a)^(k+1))⁻¹ ≤ f j := by
    have e : (H j).op x ≤ -((2*a)^(k+1))⁻¹ := (spread j (sub hj)).drop ha mp fit kp (bad j hj)
    unfold f K
    linarith only [e,show 0 ≤ (k:ℝ)*M^(k+1) by positivity]
  have b := (sum_le_sum below).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => nn j hj))
  rw [sum_const,nsmul_eq_mul] at b
  apply big.not_ge
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans
    ((le_add_of_nonneg_left (sum_nonneg (fun _ _ => penalty_nonneg _ _))).trans full)

end BGT.Gap.Power.Ratio
