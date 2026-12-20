/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioBallReturn
public import PowerGap.RatioDiameter

/-! The cost of lifting the coset representatives fits in half the radius, even when the allowed element orders are as large as the two-thirds power of that radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

theorem ten_bound {R L : ℕ} (large : 100 ≤ L) (fit : L^10 ≤ R) :
    L ≤ witness R ∧ witness R ^ 10 ≤ R := by
  have largeR := (show 1024 ≤ L^10 from (by decide : 1024 ≤ 100^10).trans
    (Nat.pow_le_pow_left large _)).trans fit
  have pos : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have t : tenth R ^ 10 = (R:ℝ) := by
    unfold tenth
    rw [← rpow_mul_natCast pos.le,show (1/10:ℝ)*(10:ℕ) = 1 by norm_num,rpow_one]
  have p := (zero_le_one.trans (tenth_one (Nat.one_le_cast.mpr (by omega) : 1 ≤ (R:ℝ))))
  rw [witness_eq (by exact_mod_cast largeR)]
  constructor
  · apply Nat.le_floor
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) p
    rw [t]
    exact_mod_cast fit
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le p) 10).trans t.le

theorem diameter_room {R L o a : ℕ} (la : 100 ≤ a) (le : L ≤ a)
    (fit : a^10 ≤ R) (orders : o^3 ≤ R^2) :
    a*o*(L+1)+R/2 ≤ R := by
  have four : (4*a^2)^3 ≤ R := by
    rw [mul_pow,← pow_mul]
    have low : 4^3 ≤ a^4 :=
      (by decide : 4^3 ≤ 100^4).trans (Nat.pow_le_pow_left la _)
    exact ((Nat.mul_le_mul_right _ low).trans (by rw [← pow_add])).trans fit
  have b : 4*a^2*o ≤ R := by
    apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow,pow_succ' R 2]
    exact Nat.mul_le_mul four orders
  have u := Nat.mul_le_mul_left (a*o) (by omega : L+1 ≤ 2*a)
  linarith only [u,b,show 2*(R/2) ≤ R by omega]

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem fit_orders {o : ℕ} (orders : o^3 ≤ R^2) :
    witness R*o*(L+1)+R/2 ≤ R := by
  have f : L^10 ≤ R := by
    refine le_trans ?_ h.within
    apply Nat.pow_le_pow_right h.lp; omega
  obtain ⟨low,high⟩ := ten_bound h.big f
  exact diameter_room (h.big.trans low) low high orders

end Parameters

end BGT.Gap.Power.Ratio
