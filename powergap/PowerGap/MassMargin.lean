/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Columns

/-! Extra covering mass from the quadratic density inequality, reserved for the two scalar restrictions and the missing columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000

variable {t i d h s : ℕ} {big : 600001 ≤ t}

theorem surplus (big : 600001 ≤ t)
    (h : 2^((t^594000)^2) ≤ s^(64*(t^300000)^2)) :
    2^(2*t^587999) ≤ s := by
  have tp : 0 < t := by omega
  by_contra! fail
  have x := Nat.pow_lt_pow_left fail (by positivity : 64*(t^300000)^2 ≠ 0)
  apply x.not_ge
  rw [← pow_mul]
  apply le_trans _ h
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = 128*t^587999*(t^300000)^2 := by
      rw [← mul_assoc,mul_right_comm 2,show 2*64 = 128 by decide]
    _ ≤ t*t^587999*(t^300000)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_succ',← pow_add]

theorem scalar_expense (big : 600001 ≤ t) (low : h ≤ 2) (dim : d ≤ t^300000) :
    h*t^431000 + (18+3)*(h*t^144000*d) ≤ t^587997 := by
  have tp : 2 ≤ t := by omega
  have first : h*t^431000 ≤ t^431001 :=
    (Nat.mul_le_mul_right _ (by omega : h ≤ t)).trans_eq (pow_succ' _ _).symm
  have last : (18+3)*(h*t^144000*d) ≤ t^444002 := by
    have k := Nat.mul_le_mul (by omega : 18+3 ≤ t) (Nat.mul_le_mul
      (Nat.mul_le_mul_right (t^144000) (show h ≤ t by omega)) dim)
    rwa [← pow_succ',← pow_add,← pow_succ'] at k
  exact (Nat.add_le_add first last).trans (power_add tp (by decide) (by decide))

theorem spare_width (big : 600001 ≤ t) (hi : i*t^144000 < t^300000) :
    7/20000 ≤ (strong big).ρ i ∧ (strong big).τ i ≤ 1/80000 := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ t^300000 := one_le_pow₀ tp
  have np' : 1 ≤ (↑(t^300000:ℕ):ℝ) := by exact_mod_cast np
  have le : 2*i ≤ t^300000 := by
    rw [mul_comm]
    refine le_trans (Nat.mul_le_mul_left _ ?_) hi.le
    exact (by omega : 2 ≤ t).trans (le_self_pow₀ tp (by decide))
  constructor
  · have f : (i:ℝ)/(t^300000:ℕ) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
      exact_mod_cast le
    change 7/20000 ≤ widthAt (t^300000) 4 i
    unfold widthAt
    linarith only [f]
  have a := cut_small np (huge_ratio big 122360 (by decide))
    (index_bound (j := t^156000) (by rw [← pow_add]) hi)
  refine a.trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) np')

theorem scalar_width (big : 600001 ≤ t) (hi : i*t^144000 < t^300000)
    (low : h ≤ 2) : (weak big).ρ 0 + 2*scalarTrack t i h + ((2:ℝ)^18)⁻¹ ≤ (strong big).ρ i := by
  have b := tower_big big 122300 (by decide)
  have a := stepError_hold (le_trans (by norm_num) b) (stage_δ big i).le (stage_limit big i) low
  obtain ⟨x,y⟩ := spare_width big hi
  have w : (weak big).ρ 0 = 3/10000 := by
    change widthAt (t^300000) 3 0 = _
    norm_num [widthAt]
  have e : scalarTrack t i h ≤ 1/80000 := by
    change stepError ((strong big).δ i) (tower t 122300) h ≤ _
    linarith only [a.1,a.2,y]
  linarith only [w,x,e]

end BGT.Gap.Power.Rotations
