/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Common
public import GrowthGap.SquareReal

/-! The common log-squared criterion, at the witness length R^(1/10).
The discrete chain in the proof is Gupta's Squared.Small.series.
Here the smaller input radius pays for all witness lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {R : ℝ}

def tenth (R : ℝ) := R ^ (1/10:ℝ)
def square (R : ℝ) := (log R)^2 / 10^223

theorem tenth_one (big : 1 ≤ R) : 1 ≤ tenth R :=
  Real.one_le_rpow big (by norm_num)

theorem tenth_le (big : 1 ≤ R) : tenth R ≤ R :=
  rpow_le_self_of_one_le big (by norm_num)

theorem tenth_lt (big : 1 < R) : tenth R < R := by
  unfold tenth
  exact (rpow_lt_rpow_of_exponent_lt big (by norm_num : (1/10:ℝ) < 1)).trans_eq (rpow_one R)

theorem tenth_log (big : 1 ≤ R) : log (tenth R) = (1/10:ℝ)*log R :=
  log_rpow (zero_lt_one.trans_le big) _

theorem square_small (big : 1 ≤ R) (low : log R ≤ 10^220) :
    exp (square R) ≤ tenth R := by
  have p := zero_lt_one.trans_le (tenth_one big)
  rw [← le_log_iff_exp_le p,tenth_log big,square]
  have s := mul_le_mul_of_nonneg_left low (log_nonneg big)
  linarith only [s,log_nonneg big]

theorem square_at_tenth (big : 1 ≤ R) (high : 2 ≤ ⌊tenth R⌋₊) :
    square R ≤ (log ⌊tenth R⌋₊)^2 / 10^220 := by
  have h : (2:ℝ) ≤ ⌊tenth R⌋₊ := by exact_mod_cast high
  have ub : tenth R ≤ (⌊tenth R⌋₊:ℝ)^2 := by nlinarith [Nat.lt_floor_add_one (tenth R)]
  have l := log_le_log (zero_lt_one.trans_le (tenth_one big)) ub
  rw [tenth_log big,log_pow] at l
  norm_num at l
  have b : log R ≤ 20 * log ⌊tenth R⌋₊ := by linarith
  unfold square
  linarith only [pow_le_pow_left₀ (log_nonneg big) b 2,sq_nonneg (log ⌊tenth R⌋₊)]

/-- An absolute log-volume hypothesis. This conclusion also applies when
the original group is finite or virtually nilpotent. -/
theorem common_square (big : 1 ≤ R) : Common ⌊R⌋₊ ⌊tenth R⌋₊ (square R) := by
  intro F _ _ S s top cap
  have bound := (Nat.cast_le (α := ℝ) |>.mpr
    (card_at s (Nat.floor_mono (tenth_le big)))).trans cap
  apply series_of_short
  rcases lt_or_ge ⌊tenth R⌋₊ 2 with lo|hi
  · have lr := log_lt_log (zero_lt_one.trans_le (tenth_one big))
      ((Nat.floor_lt (zero_le_one.trans (tenth_one big))).mp lo)
    rw [tenth_log big,Nat.cast_ofNat] at lr
    have low : log R ≤ 10^220 := by
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    have u := Nat.le_floor (bound.trans (square_small big low))
    apply ShortChain.start
    intro x _
    exact Squared.small_ball s u x (by rw [top]; trivial)
  rcases Squared.cases s top (by omega : 1 ≤ ⌊tenth R⌋₊)
    (bound.trans (exp_le_exp.mpr (square_at_tenth big hi))) with all|⟨n,v,le,_⟩
  · exact .start (fun x _ => all x)
  rw [← top]
  exact v.series.mono (pow_subset_pow_right s.unit ((Squared.width_le _).trans le))

universe u
variable {G : Type u} [Group G]

theorem short_series_squared (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (big : 1 ≤ R)
    (cap : log ((ball A R).card:ℝ) ≤ (log R)^2 / 10^223) :
    SeriesAt (ball A (R^(1/10:ℝ))) ⊤ := by
  classical
  have sz : 0 < ((ball A R).card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,one_mem_pow (mark_unit A)⟩)
  have h := (common_square big).series A top ((log_le_iff_le_exp sz).mp cap)
  simpa only [ball,tenth,Nat.floor_natCast] using h

end BGT.Gap.Power
