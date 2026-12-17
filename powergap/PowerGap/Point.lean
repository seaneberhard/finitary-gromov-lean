/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Test

/-! A simultaneous choice lemma for finitely many upper and lower tests.
The conditions make the dependence on the number of tests explicit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a M B L : ℝ} {k : ℕ}
namespace Potential
variable {P : Potential ι}

theorem Spread.cost (s : P.Spread k M) (ha : 0 < a) (x : ι → ℝ) :
    (P.reciprocal k a ha).op x ≤ (k:ℝ)*((a+P.f x)^(k+1))⁻¹ * (M*P.f x-2) := by
  rw [op_reciprocal]
  have pos := add_pos_of_pos_of_nonneg ha (P.nonneg x)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : ((k:ℝ)+1)/(a+P.f x) * (∑ i, P.d x i ^ 2) ≤ 4*((k:ℝ)+1) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    nlinarith only [mul_le_mul_of_nonneg_left (s.grad x) (by positivity : 0 ≤ (k:ℝ)+1),
      mul_nonneg ha.le (by positivity : 0 ≤ (k:ℝ)+1)]
  linarith only [hi,s.lap x]

theorem Spread.bound (s : P.Spread k M) (ha : 0 < a) (mp : 0 < M) (x : ι → ℝ) :
    (P.reciprocal k a ha).op x ≤ (k:ℝ)*M^(k+1) := by
  apply (s.cost ha x).trans
  have pos := add_pos_of_pos_of_nonneg ha (P.nonneg x)
  rcases le_or_gt (M*P.f x) 2 with small|large
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr small)).trans (by positivity)
  have b : 1 ≤ M*(a+P.f x) := by nlinarith [mul_pos mp ha]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [inv_mul_le_iff₀ (by positivity),← mul_pow,mul_comm (a + P.f x) M]
  exact (show M * P.f x - 2 ≤ M * (a + P.f x) by nlinarith only [mul_pos mp ha]).trans
    (le_self_pow₀ b (Nat.succ_ne_zero k))

theorem Spread.drop (s : P.Spread k M) (ha : 0 < a) (mp : 0 < M)
    (fit : M*a ≤ 1) (kp : 1 ≤ k) {x : ι → ℝ} (small : P.f x ≤ a) :
    (P.reciprocal k a ha).op x ≤ -((2*a)^(k+1))⁻¹ := by
  have pos := add_pos_of_pos_of_nonneg ha (P.nonneg x)
  have one : (1:ℝ) ≤ k := by exact_mod_cast kp
  have lo : ((2*a)^(k+1))⁻¹ ≤ (k:ℝ)*((a+P.f x)^(k+1))⁻¹ :=
    (inv_anti₀ (pow_pos pos _) (pow_le_pow_left₀ pos.le (by linarith) (k+1))).trans
      (le_mul_of_one_le_left (by positivity) one)
  apply (s.cost ha x).trans
  have t : M*P.f x-2 ≤ -1 := by linarith [mul_le_mul_of_nonneg_left small mp.le]
  exact (mul_le_mul_of_nonneg_left t (by positivity)).trans (by rw [mul_neg_one]; exact neg_le_neg lo)

end Potential

variable {I J : Type}

theorem sum_forced {s : Finset I} {f : I → ℝ} {b : ℝ}
    (pos : 0 ≤ b) (bd : ∀ i ∈ s, f i ≤ b) (i : I) (hi : i ∈ s) :
    ∑ j ∈ s, f j ≤ s.card * b + f i := by
  classical
  have h := sum_le_sum (s := s.erase i) (fun j hj => bd j (mem_of_mem_erase hj))
  rw [sum_const,nsmul_eq_mul] at h
  conv_lhs => rw [← sum_erase_add _ _ hi]
  exact add_le_add_left (h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) pos)) _

open Potential in
theorem test_point (s : Finset I) (u : Finset J)
    (v : I → ι → ℝ) (Q : J → Potential ι) (unit : ∀ i ∈ s, v i ⬝ᵥ v i ≤ 1)
    (spread : ∀ j ∈ u, (Q j).Spread k M) (ha : 0 < a) (mp : 0 < M)
    (fit : M*a ≤ 1) (kp : 1 ≤ k)
    (charge : 2 * (Fintype.card ι:ℝ) + s.card + u.card*((k:ℝ)*M^(k+1)) ≤ B)
    (large : 2 ≤ L) (up : B < exp L) (low : B < ((2*a)^(k+1))⁻¹) :
    ∃ x : ι → ℝ, (∀ i ∈ s, v i ⬝ᵥ x < L) ∧ ∀ j ∈ u, a < (Q j).f x := by
  let F := fun i => linear (v i)
  let H := fun j => (Q j).reciprocal k a ha
  obtain ⟨x,h⟩ := ((total s F).add (total u H)).exists_good
  rw [op_add,op_total,op_total] at h
  have e (i : I) (hi : i ∈ s) : (F i).op x ≤ 1 := linear_bound _ _ (unit _ hi)
  have b (j : J) (hj : j ∈ u) : (H j).op x ≤ (k:ℝ)*M^(k+1) := (spread j hj).bound ha mp x
  refine ⟨x,?_,?_⟩
  · intro i hi
    by_contra! no
    have t := sum_le_sum b
    rw [sum_const,nsmul_eq_mul] at t
    have r := sum_forced zero_le_one e i hi
    have d : (F i).op x ≤ -exp L := (linear_drop _ _ (unit i hi) (large.trans no)).trans
      (neg_le_neg (exp_le_exp.mpr no))
    linarith only [h,charge,up,t,r,d]
  intro j hj
  by_contra! no
  have t := sum_le_sum e
  rw [sum_const,nsmul_eq_mul] at t
  have r := sum_forced (by positivity : 0 ≤ (k:ℝ)*M^(k+1)) b j hj
  have d : (H j).op x ≤ -((2*a)^(k+1))⁻¹ := (spread j hj).drop ha mp fit kp no
  linarith only [h,charge,low,t,r,d]

end BGT.Gap.Power.Test
