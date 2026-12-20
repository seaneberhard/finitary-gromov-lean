/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SymmetricCost

/-! Explicit integer parameters for the one-sided tensor bound. -/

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

set_option exponentiation.threshold 25000000
variable {t d i j : ℕ}

theorem code_choose_cost (big : 6000001 ≤ t) (hi : i ≤ 6000000)
    (hj : j ≤ 6000000) (size : d ≤ t^6000000) :
    4*t^i*(d+t^j-1).choose (t^j) ≤ 2^(t^(j+3)) := by
  have tp : 0 < t := by omega
  have n : d+t^j-1 ≤ 4*t^6000000 := by
    have := Nat.pow_le_pow_right tp hj
    omega
  have lim : 4*t^6000000 ≤ 2^(t^2) := by
    calc
      _ ≤ t*t^6000000 := Nat.mul_le_mul_right _ (by omega)
      _ = t^6000001 := (pow_succ' _ _).symm
      _ ≤ (2^t)^6000001 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ 2^(t^2) := by
        rw [← pow_mul,sq]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left t big)
  calc
    _ ≤ 2^(t^2) * (2^(t^2))^(t^j) :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp hi)).trans lim)
        ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (n.trans lim) _))
    _ = 2^(t^2 * (t^j+1)) := by rw [pow_mul,pow_succ' (2^(t^2)) (t^j)]
    _ ≤ _ := by
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [show j+3 = 2+(j+1) by omega,pow_add,pow_succ t j]
      refine Nat.mul_le_mul_left _ ?_
      have h : 0 < t^j := pow_pos tp j
      have := Nat.mul_le_mul_left (t^j) (by omega : 2 ≤ t)
      omega

theorem SmallAngles.power_price [FiniteDimensional ℝ E] (big : 6000001 ≤ t)
    (size : finrank ℝ E ≤ t^6000000) (h : SmallAngles s f (invPower t i))
    (hi : 1 ≤ i) (hj : 1 ≤ j) (room : j+(i+i) = 6000001) :
    s.card ≤ 2^(t^(j+3)) := by
  have tp : 0 < t := by omega
  let d := finrank ℝ E
  have p := invPower_pos big i
  have cheap : 8*((d+t^j-1:ℕ):ℝ)*invPower t i^2 ≤ power t j := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),
      power_mul,room]
    have a : 8*(d+t^j-1) ≤ t^6000001 := by
      refine le_trans (b := 16*t^6000000) ?_ ?_
      · have := Nat.pow_le_pow_right tp (show j ≤ 6000000 by omega)
        unfold d
        omega
      · rw [pow_succ' t 6000000]
        exact Nat.mul_le_mul_right _ (by omega)
    unfold power
    exact_mod_cast a
  have two := (by omega : 2 ≤ t).trans (Nat.le_self_pow (by omega : j ≠ 0) t)
  have e := h.short_price p ((invPower_tiny big hi).trans (by norm_num)) (t^j) two cheap
  rw [invPower,mul_comm,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),
    mul_right_comm] at e
  unfold power at e
  have a : s.card ≤ 4*t^i*(finrank ℝ E+t^j-1).choose (t^j) := by exact_mod_cast e
  exact a.trans (code_choose_cost big (by omega) (by omega) size)

end Sketch
end BGT.Gap.Power.Rotations
