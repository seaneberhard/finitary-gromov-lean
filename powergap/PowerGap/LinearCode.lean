/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PowerCode

/-! A one-sided code in a d by n rectangle has logarithmic size proportional to d at fixed n and angle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}


set_option exponentiation.threshold 4800000
variable {t d m i j : ℕ}

theorem angular_rectangle_cost (big : 2400001 ≤ t) (hi : i ≤ 2400000)
    (hj : j ≤ 1200000) (dim : d ≤ t^1200000) (dp : 0 < d) (size : m ≤ d*t^1200000) :
    4*t^i*(m+d*t^j-1).choose (d*t^j) ≤ 2^(d*t^(j+3)) := by
  have tp : 0 < t := by omega
  have n : m+d*t^j-1 ≤ 4*t^2400000 := by
    have h : d*t^1200000 ≤ t^2400000 :=
      (Nat.mul_le_mul_right _ dim).trans_eq (pow_add t 1200000 1200000).symm
    have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp hj)
    omega
  have lim : 4*t^2400000 ≤ 2^(t^2) := by
    calc
      _ ≤ t*t^2400000 := Nat.mul_le_mul_right _ (by omega)
      _ = t^2400001 := (pow_succ' _ _).symm
      _ ≤ (2^t)^2400001 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ 2^(t^2) := by
        rw [← pow_mul,sq]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left t big)
  calc
    _ ≤ 2^(t^2) * (2^(t^2))^(d*t^j) :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp hi)).trans lim)
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (n.trans lim) _))
    _ = 2^(t^2 * (d*t^j+1)) := by rw [pow_mul 2 (t^2),pow_succ' (2^(t^2)) (d*t^j)]
    _ ≤ _ := by
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [show j+3 = 2+(j+1) by omega,pow_add,pow_succ t j,
        mul_left_comm d,← mul_assoc d]
      refine Nat.mul_le_mul_left _ ?_
      have h : 0 < d*t^j := Nat.mul_pos dp (pow_pos tp j)
      have := Nat.mul_le_mul_left (d*t^j) (by omega : 2 ≤ t)
      omega

theorem SmallAngles.rectangle_price [FiniteDimensional ℝ E] (big : 2400001 ≤ t)
    (dim : d ≤ t^1200000) (dp : 0 < d) (size : finrank ℝ E ≤ d*t^1200000)
    (h : SmallAngles s f (invPower t i)) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (room : j+(i+i) = 1200001) :
    s.card ≤ 2^(d*t^(j+3)) := by
  have tp : 0 < t := by omega
  have p := invPower_pos big i
  have cheap : 8*((finrank ℝ E+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(finrank ℝ E+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add,room,pow_succ' t 1200000,mul_left_comm]
      refine le_trans (b := 16*(d*t^1200000)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp (show j ≤ 1200000 by omega))
        omega
      · exact Nat.mul_le_mul_right _ (by omega)
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (by omega : j ≠ 0) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  have e := h.short_price p ((invPower_tiny big hi).trans (by norm_num)) _ two cheap
  rw [invPower,mul_comm,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),
    mul_right_comm] at e
  unfold power at e
  have a : s.card ≤ 4*t^i*(finrank ℝ E+d*t^j-1).choose (d*t^j) := by exact_mod_cast e
  exact a.trans (angular_rectangle_cost big (by omega) (by omega) dim dp size)


end Sketch
end BGT.Gap.Power.Rotations
