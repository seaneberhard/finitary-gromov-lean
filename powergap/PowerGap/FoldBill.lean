/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldCarry

/-! Dyadic lengths and a common exponent for all requested precisions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
namespace ShortProbes
open Sketch

variable {n d h i m B t j k H J : ℕ}
set_option exponentiation.threshold 25000000

def penalty (H J : ℕ) :=
  separationIndex H+1+(separationIndex H+2)*(2*(separationIndex H+1)*J)

theorem clock_j (big : 6000001 ≤ t) (hi : n ≤ 2^t) :
    4*n^(12*(100*t^10)) ≤ 2^(t^12) := by
  have a : 0 < t^11 := by positivity
  have b : 1202*t^11 ≤ t^12 := by
    rw [pow_succ' t 11]; exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ 2^2*(2^t)^(12*(100*t^10)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = 2^(2+1200*t^11) := by
      rw [← pow_mul,← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem penalty_bound (big : 6000001 ≤ t) (steps : 2*(separationIndex H+1) ≤ t)
    (jp : 1 ≤ J) : penalty H J ≤ t^3*J := by
  have p : t ≤ t*J := Nat.le_mul_of_pos_right _ jp
  have s : t ≤ t*(t*J) := p.trans (Nat.le_mul_of_pos_left _ (by omega))
  calc
    _ ≤ t+t*(t*J) := Nat.add_le_add (by omega)
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ steps))
    _ ≤ 2*(t*(t*J)) := by omega
    _ ≤ t*(t*(t*J)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem price_precision (big : 6000001 ≤ t) (steps : 2*(separationIndex H+1) ≤ t)
    (jp : 1 ≤ J) :
    t+1+t*(100*t^10*penalty H J) < t^16*J := by
  have a : t ≤ t^15*J := (Nat.le_self_pow (by decide : (15:ℕ) ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ jp)
  have p : t*(100*t^10*penalty H J) ≤ t^15*J := by
    calc
      _ ≤ t*(t*t^10*(t^3*J)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
          (penalty_bound big steps jp))
      _ = _ := by ring
  have r : 3*(t^15*J) ≤ t^16*J :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans_eq (by ring)
  omega

theorem price_length (big : 6000001 ≤ t) (hi : n ≤ 2^t)
    (words : m^H ≤ n^6) (steps : 2*(separationIndex H+1) ≤ t) (jp : 1 ≤ J) :
    ((2^(t^8)+2^(t^8))+(2^(t^8)+2^(t^8)))*m^H*
      (1+4^(2*(separationIndex H+1)))^J ≤ 2^(t^16*J) := by
  have p : 1+4^(2*(separationIndex H+1)) ≤ 2^(t^8) := by
    have v := Nat.pow_le_pow_right (by decide : 0 < 4) steps
    calc
      _ ≤ 2*4^t := by have : 1 ≤ (4:ℕ)^t := Nat.one_le_pow _ _ (by decide); omega
      _ = 2^(1+2*t) := by
        rw [pow_add,pow_one,pow_mul,show (2:ℕ)^2 = 4 by decide]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := length_base big; omega)
  have a : (2^(t^8)+2^(t^8))+(2^(t^8)+2^(t^8)) ≤ 2^(t^8+2) := by
    rw [pow_add]; omega
  have b : m^H ≤ 2^(t*6) :=
    words.trans ((Nat.pow_le_pow_left hi 6).trans_eq (pow_mul 2 t 6).symm)
  have w : t^8 ≤ t^8*J := Nat.le_mul_of_pos_right _ jp
  have z : 3*(t^8*J) ≤ t^16*J := by
    have e : 3*(t^8*J) ≤ t^9*J :=
      (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans_eq (by ring)
    exact e.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))
  refine (Nat.mul_le_mul (Nat.mul_le_mul a b) (Nat.pow_le_pow_left p J)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := length_base big
  omega

end ShortProbes
end BGT.Gap.Power.Rotations
