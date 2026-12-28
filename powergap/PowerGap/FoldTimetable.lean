/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldBands

/-! The same schedule handles every level of the displacement argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
namespace ShortProbes
open Sketch

variable {n d h i m B t j k H J : ℕ}
set_option exponentiation.threshold 25000000

theorem length_base (big : 6000001 ≤ t) :
    3+(t^7+t*6) ≤ t^8 := by
  have t1 : 1 ≤ t := by omega
  have w : 3+t*6 ≤ t^7 := by
    calc
      _ ≤ t*7 := by omega
      _ ≤ t*t := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right t1 (by decide)
  exact (show 3+(t^7+t*6) ≤ t^7*2 by omega).trans
    (by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega))

theorem time_budget (big : 6000001 ≤ t) (hi : n ≤ 2^t)
    (words : m^H ≤ n^6) (ht : i ≤ t^2) :
    4*(16^i*m^H+1) ≤ 2^(t^8) := by
  have s : m^H ≤ 2^(t*6) := words.trans
    ((Nat.pow_le_pow_left hi 6).trans_eq (pow_mul 2 t 6).symm)
  have w : 16^i ≤ 2^(t^7) := by have := local_ceil big ht; omega
  have a : 16^i*m^H ≤ 2^(t^7+t*6) :=
    (Nat.mul_le_mul w s).trans_eq (pow_add 2 (t^7) (t*6)).symm
  calc
    _ ≤ 2^3*2^(t^7+t*6) := by
      have q : 0 < (2:ℕ)^(t^7+t*6) := by positivity
      norm_num
      omega
    _ = 2^(3+(t^7+t*6)) := (pow_add 2 _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (length_base big)

theorem deep_large (_big : 6000001 ≤ t) (hi : n ≤ 2^t) : n ≤ deep t := by
  have a : t ≤ t^8 := (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _)
  exact hi.trans (Nat.pow_le_pow_right (by decide)
    (a.trans (by omega : t^8 ≤ t^8+1)))

theorem deep_count (big : 6000001 ≤ t) (hi : n ≤ 2^t) (words : m^H ≤ n^6) :
    4*m^H ≤ deep t := by
  have w := time_budget big hi words (Nat.zero_le _)
  simp only [pow_zero,one_mul] at w
  exact (show 4*m^H ≤ 2^(t^8) by omega).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem deep_schedule (big : 6000001 ≤ t) (nn : 6000001 ≤ n) (hi : n ≤ 2^t)
    (ks : 1 ≤ k) (slots : 1+B*k ≤ m) (width : m ≤ n) (gain : 32*n^3 ≤ 2^k)
    (kn : k ≤ n) (words : m^H ≤ n^6) (ht : i ≤ t^2) :
    Schedule n B H k m (level (deep t)) (base (deep t))
      (((16^i:ℕ):ℝ)*fine (deep t) H) (fine (deep t) H) := by
  have large := deep_large big hi
  refine set_schedule (le_trans (by omega : 4096 ≤ n) large) large ks slots width gain
    (kn.trans large) ?_
  have s : 16^i*m^H ≤ deep t :=
    (show 16^i*m^H ≤ 2^(t^8) by have := time_budget big hi words ht; omega).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have a : m^H ≤ deep t := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (16:ℕ)^i)).trans s
  exact le_trans (le_of_eq (show (m^H)^2*16^i=m^H*(16^i*m^H) by ring))
    ((Nat.mul_le_mul a s).trans_eq (sq _).symm)

theorem deep_room (big : 6000001 ≤ t) (hi : n ≤ 2^t) (words : B^H ≤ n^6) :
    2*((B^H:ℕ):ℝ)*base (deep t) + 2*((2:ℝ)^(t^12))⁻¹ ≤ ((2:ℝ)^(t^8))⁻¹/2 := by
  have d : 4*deep t ≤ 2^(t^12) := by
    unfold deep
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have p : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
    have a : t^8*4 ≤ t^9 := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    exact (show 2+(t^8+1) ≤ t^9 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have tp : t ≤ 2^t := (Nat.lt_two_pow_self).le
  have e := test_room (le_trans (by omega : 4096 ≤ t) (deep_large big tp))
    (deep_count big hi words) d
  refine e.trans_eq ?_
  simp only [deep,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) (t^8),mul_inv_rev]
  ring

end ShortProbes
end BGT.Gap.Power.Rotations
