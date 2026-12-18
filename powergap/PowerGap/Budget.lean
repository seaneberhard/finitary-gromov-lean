/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Iteration

/-! An integer covering budget for a block of dimension d. Splitting a space into dimensions a and b frees the full uniform price nrh in the exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {n h r d e a b s t u l : ℕ}

/-- Measured in units of 1/(2 n²) bits. -/
def allowance (n h r d : ℕ) : ℕ := (n*d+n*(d-r))*h

def Dense (n h r d s : ℕ) : Prop :=
  2^(allowance n h r d) ≤ s^(2*n^2)

theorem dense_start (dim : d ≤ n) (count : 2^h ≤ s) : Dense n h r d s := by
  refine le_trans ?_ (Nat.pow_le_pow_left count _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold allowance
  rw [mul_comm h]
  apply Nat.mul_le_mul_right
  rw [two_mul,sq n]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ dim) (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans dim))

theorem allowance_sum (n h r a b : ℕ) (ha : r ≤ a) (hb : r ≤ b) :
    allowance n h r (a+b) = allowance n h r a + allowance n h r b + n*r*h := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold allowance
  rw [add_assoc r x, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring

theorem Dense.positive (high : Dense n h r d s) (np : 0 < n) : 0 < s := by
  by_contra! le
  have eq : s = 0 := by omega
  unfold Dense at high
  rw [eq,zero_pow (by positivity : 2*n^2 ≠ 0)] at high
  exact (by positivity : 0 < (2:ℕ)^allowance n h r d).not_ge high

theorem Dense.dimension (high : Dense n h r d s) (np : 0 < n) (dp : 0 < d)
    (vol : s ≤ 2^(16*d^2)) : h ≤ 32*n*d := by
  have m := high.trans (Nat.pow_le_pow_left vol (2*n^2))
  rw [← pow_mul] at m
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp m
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos np dp)
  calc
    _ ≤ allowance n h r d := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ ≤ 16*d^2*(2*n^2) := le
    _ = _ := by ring

theorem Dense.descend (high : Dense n h r (a+b) s)
    (ha : r ≤ a) (hb : r ≤ b) (cover : s ≤ l*(t*u)) (loss : l^(2*n^2) ≤ 2^(n*r*h)) :
    Dense n h r a t ∨ Dense n h r b u := by
  have eq := high.trans (Nat.pow_le_pow_left cover (2*n^2))
  rw [allowance_sum _ _ _ _ _ ha hb,pow_add,pow_add,mul_pow,mul_pow] at eq
  have r : 2^(allowance n h r a)*2^(allowance n h r b) ≤ t^(2*n^2)*u^(2*n^2) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(n*r*h))
    exact eq.trans ((Nat.mul_le_mul_right _ loss).trans_eq (mul_comm _ _))
  by_contra! fail
  obtain ⟨l1,l2⟩ := fail
  exact r.not_gt (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge l1) (lt_of_not_ge l2))

theorem enough_loss {w : ℕ} (room : 2*n*w ≤ r*h) :
    (2^w)^(2*n^2) ≤ (2:ℕ)^(n*r*h) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    w*(2*n^2) = n*(2*n*w) := by ring
    _ ≤ n*(r*h) := Nat.mul_le_mul_left _ room
    _ = _ := by ring

theorem Dense.mass (high : Dense n h r d s) (dim : h ≤ 32*n*d) :
    2^(h^2) ≤ s^(64*n^2) := by
  have a := Nat.pow_le_pow_left high 32
  rw [← pow_mul,← pow_mul,show 2*n^2*32 = 64*n^2 by ring] at a
  apply le_trans _ a
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = h*h := sq h
    _ ≤ 32*n*d*h := Nat.mul_le_mul_right _ dim
    _ = n*d*h*32 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end BGT.Gap.Power.Rotations
