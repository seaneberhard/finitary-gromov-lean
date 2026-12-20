/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenRank

/-! The entropy and tuple counts fit with a polynomial amount of slack. The interpolation power is much smaller than the order cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000
variable {t d e h i j k l m n Q N : ℕ}

theorem width_pos (big : 6000001 ≤ t) : 0 < width t :=
  Nat.mul_pos (by decide) (pow_pos (by omega) _)

theorem width_le (big : 6000001 ≤ t) : width t ≤ t^5 := by
  rw [width,pow_succ' t 4]
  exact Nat.mul_le_mul_right _ (by omega)

theorem power_two (big : 6000001 ≤ t) (le : k ≤ 6000000) : t^k ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem bin_price (big : 6000001 ≤ t) (q : Q ≤ t^1100461) :
    binCount Q (width t) ≤ 2^(t^8) := by
  have tp : 0 < t := by omega
  have a : 256*Q+1 ≤ t^1100462 := by
    have v : 0 < t^1100461 := by positivity
    rw [pow_succ' t 1100461]
    exact (show 256*Q+1 ≤ 257*t^1100461 by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have b : (256*Q+1)*(256*Q+1) ≤ 2^(t^2) :=
    (Nat.mul_le_mul a a).trans (by rw [← pow_add]; exact power_two big (by decide))
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ (width_le big)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem bins_fit (big : 6000001 ≤ t) (q : Q ≤ t^1100461) (dim : d ≤ t^3000001)
    (upper : h ≤ 2000000) :
    32*(d*t^h)*binCount Q (width t) ≤ 2^(t^12) := by
  have tp : 0 < t := by omega
  have a : 32*(d*t^h) ≤ 2^(t^2) := by
    refine (Nat.mul_le_mul (by omega : 32 ≤ t) (Nat.mul_le_mul_right _ dim)).trans ?_
    rw [← pow_add,← pow_succ']
    exact power_two big (by omega)
  refine (Nat.mul_le_mul a (bin_price big q)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (power_add (by omega) (by decide) (by decide))

theorem tests_fit (big : 6000001 ≤ t) (q : Q ≤ t^1100461) :
    Fintype.card (Fin Q × Bool) ≤ t^1100462 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ t 1100461]
  exact Nat.mul_le_mul q (by omega)

theorem test_count (big : 6000001 ≤ t) (q : Q ≤ t^1100461)
    (lower : 1100463 ≤ h) (d : ℕ) :
    d*2 * (1+Fintype.card (Fin Q × Bool)) ≤ d*t^h := by
  have e := tests_fit big q
  have v : 0 < t^1100462 := by exact pow_pos (by omega) _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < t) lower)
  rw [pow_succ' t 1100462]
  exact (show _ ≤ 4*t^1100462 from (by omega : 2*(1+Fintype.card (Fin Q × Bool)) ≤ 4*t^1100462)).trans
    (Nat.mul_le_mul_right _ (by omega))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
