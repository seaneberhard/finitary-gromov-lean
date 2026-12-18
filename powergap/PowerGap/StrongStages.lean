/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StageCost

/-! A concrete choice of all three scalar tests within the tolerance between consecutive strong cuts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000

variable {t i n k j : ℕ}

def tower (t k : ℕ) := (2:ℝ)^(t^k)
def scalarTrack (t i h : ℕ) := stepError (gap (t^156000) (tower t 122360) i) (tower t 122300) h

theorem tower_one (t k : ℕ) : 1 ≤ tower t k :=
  one_le_pow₀ (by norm_num)

theorem tower_pos (t k : ℕ) : 0 < tower t k := zero_lt_one.trans_le (tower_one _ _)

theorem tower_raise (big : 600001 ≤ t) {m : ℕ} (l : k < j) (small : m ≤ t) :
    (tower t k)^m ≤ tower t j := by
  have tp : 0 < t := by omega
  rw [tower,tower,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ small).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right tp l)))

theorem tower_big (big : 600001 ≤ t) (k : ℕ) (l : 2 ≤ k) : 80000 ≤ tower t k := by
  have tp : 1 ≤ t := by omega
  have pos : 1 ≤ (↑(t^300000:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ tp)
  exact (le_mul_of_one_le_right (by norm_num) pos).trans (huge_ratio big k l)

theorem stage_limit (big : 600001 ≤ t) (i : ℕ) :
    (strong big).δ i*(tower t 122300)^24 ≤ (strong big).τ i := by
  let z := tower t 122360
  let B := tower t 122300
  change gap _ z i*B^24 ≤ cut _ z i
  have zp : 0 < z := tower_pos _ _
  have b : 3 ≤ B := le_trans (by norm_num) (tower_big big 122300 (by decide))
  have fit : 3*B^24 ≤ z := (mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ B^24)).trans
      ((pow_succ' B 24).symm.le.trans (tower_raise big (by decide) (by omega)))
  rw [gap_exact zp,mul_right_comm]
  apply mul_le_of_le_one_left (by unfold cut; positivity)
  rw [div_mul_eq_mul_div,div_le_one zp]
  exact fit

theorem strong_dim (big : 600001 ≤ t) (dim : n ≤ t^300000) (k : ℕ) (l : 2 ≤ k) :
    (n:ℝ) ≤ tower t k := by
  exact (Nat.cast_le.mpr dim).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans (huge_ratio big k l))

theorem stage_δ (big : 600001 ≤ t) (i : ℕ) : 0 < (strong big).δ i := by
  change 0 < gap _ (tower t 122360) i
  have p := tower_pos t 122360
  unfold gap
  positivity

def scalarStages (big : 600001 ≤ t) (dim : n ≤ t^300000) (hi : i*t^144000 < t^300000) :
    Stages n (t^144000) ((strong big).τ i) :=
  scaleStages (strong big).rp (tower_one t 4) (strong_dim big dim 4 (by decide))
    (le_trans (by norm_num) (tower_big big 122300 (by decide)))
    (tower_raise big (by decide) (by omega)) (stage_δ big i).le (stage_limit big i)
    ((strong big).range _ hi).2.le

theorem stage_rank (big : 600001 ≤ t) (dim : t^293999 ≤ n) : 3*t^144000 ≤ n := by
  have p : 0 < t := by omega
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t 144000).symm.le.trans ((Nat.pow_le_pow_right p (by decide)).trans dim))

theorem stage_price (big : 600001 ≤ t) : 3*t^431000 ≤ t^431500 := by
  have p : 0 < t := by omega
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t 431000).symm.le.trans (Nat.pow_le_pow_right p (by decide)))

end BGT.Gap.Power.Rotations
