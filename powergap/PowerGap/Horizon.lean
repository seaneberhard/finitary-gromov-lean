/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Iteration

/-! Elementary comparison of the dimension, logarithmic horizon and logarithmic target. No large numeral powers need to be evaluated. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

variable {q d a N : ℕ}

theorem binomial_discount (q d : ℕ) (le : d ≤ q) :
    (q-d) * (q+1)^d ≤ q*q^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have id : (q-(d+1)) * (q+1) ≤ (q-d)*q := by
      have e : q-d = q-(d+1)+1 := by omega
      rw [e,add_mul,mul_add,mul_one,one_mul]
      omega
    rw [pow_succ',pow_succ' q,← mul_assoc,← mul_assoc q q]
    calc
      _ ≤ ((q-d)*q) * (q+1)^d := Nat.mul_le_mul_right _ id
      _ = q * ((q-d) * (q+1)^d) := by ac_rfl
      _ ≤ q*(q*q^d) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [mul_assoc]

theorem binomial_block (p : 0 < q) (small : 2*d ≤ q) :
    (q+1)^d ≤ 2*q^d := by
  apply Nat.le_of_mul_le_mul_left _ p
  have a := binomial_discount q d (by omega)
  calc
    q * (q+1)^d ≤ (2*(q-d)) * (q+1)^d := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((q-d)*(q+1)^d) := mul_assoc _ _ _
    _ ≤ 2*(q*q^d) := Nat.mul_le_mul_left 2 a
    _ = _ := by ac_rfl

theorem comparison (p : 0 < q) (small : 2*d ≤ q) {j : ℕ} (slack : 2^j ≤ q+1)
    (split : a+1 = d*j) : (q+1)^a ≤ q^(a+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
  calc
    _ = (q+1)^(d*j) := by rw [← split,pow_succ]
    _ ≤ (2*q^d)^j := by rw [pow_mul]; exact Nat.pow_le_pow_left (binomial_block p small) j
    _ = q^(a+1)*2^j := by rw [mul_pow,← pow_mul,← split,mul_comm]
    _ ≤ q^(a+1)*(q+1) := Nat.mul_le_mul_left _ slack

theorem horizon_price (i : ℕ) (p : 0 < N) (pay : (10001:ℕ)^a ≤ 10000^(a+1)) :
    (N*10001^i)^a ≤ (level (N^2) i)^(a+1) := by
  unfold level
  rw [mul_pow,mul_pow,← pow_mul 10001,← pow_mul 10000,mul_comm i a,mul_comm i (a+1),
    pow_mul 10001,pow_mul 10000]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right p (Nat.le_succ a)).trans
    (Nat.pow_le_pow_left (Nat.le_self_pow (by decide) N) _)) (Nat.pow_le_pow_left pay i)

theorem target_price (i : ℕ) (p : 0 < N) (pay : (10001:ℕ)^a ≤ 10000^(a+1)) :
    (N*10001^i)^(a+(a+1)) ≤ (level (N^2) i * 10001^i)^(a+1) := by
  rw [pow_add,mul_pow (level _ i),mul_pow N  _ (a+1),← mul_assoc]
  unfold level
  rw [sq N,mul_assoc N N,mul_comm N (N * 10000^i),mul_pow (N * 10000^i)]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  rw [mul_pow,mul_pow,← pow_mul 10001,← pow_mul 10000,mul_comm i a,mul_comm i (a+1),
    pow_mul 10001,pow_mul 10000]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right p (Nat.le_succ a)) (Nat.pow_le_pow_left pay i)

end BGT.Gap.Power.Rotations
