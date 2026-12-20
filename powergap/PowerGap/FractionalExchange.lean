/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Fractional

/-! Real radii at the fractional induction rate. The factor two from the floor of the weight fits in the coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

namespace Fractional

set_option exponentiation.threshold 25000000

variable {M i : ℕ} {R u x : ℝ}

theorem exchange (highM : 100 ≤ M) (hu : 0 ≤ u) (nn : 0 ≤ x)
    (upper : x < 10^10*(level M i:ℝ)) :
    coefficient M (1+u) * x^(1+u) < log (((baseAt M i)^(weight u i):ℕ):ℝ) := by
  have mp : 0 < M := by omega
  have p : 0 < 1+u := by positivity
  have a : x < (10^10*(M:ℝ))*10000^i := by
    unfold level at upper
    push_cast at upper
    rwa [mul_assoc]
  have logtwo : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ < coefficient M (1+u) * ((10^10*(M:ℝ))*10000^i)^(1+u) :=
      mul_lt_mul_of_pos_left (rpow_lt_rpow nn a p) (coefficient_pos highM _)
    _ = (M:ℝ)/100 * ((10000:ℝ)^i * ((10000:ℝ)^i)^u) := by
      rw [mul_rpow (by positivity) (by positivity),← mul_assoc,coefficient_at highM,
        rpow_add (by positivity : 0 < (10000:ℝ)^i),rpow_one]
    _ ≤ (M:ℝ)/100 * ((10000:ℝ)^i * (2*weight u i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (high hu i) (by positivity))
        (by positivity)
    _ = (weight u i:ℝ)*((level M i:ℝ)*(1/50)) := by
      unfold level
      push_cast
      ring
    _ ≤ (weight u i:ℝ)*((level M i:ℝ)*log 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [logtwo])
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
      unfold baseAt
      simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]

def Levels (M : ℕ) (u : ℝ) : Prop := ∀ i : ℕ, Criterion (baseAt M i) (weight u i)

theorem Levels.common (h : Levels M u) (highM : 100 ≤ M)
    (hu : 0 ≤ u) (big : 1 ≤ R) :
    Common ⌊R⌋₊ ⌊tenth R⌋₊ (coefficient M (1+u) * (log R)^(1+u)) := by
  have ha : 1 ≤ 1+u := by linarith
  intro G _ _ S s top size
  have bound := (Nat.cast_le (α := ℝ) |>.mpr
    (card_at s (Nat.floor_mono (tenth_le big)))).trans size
  apply series_of_short
  rw [← top]
  rcases le_total (log R) (10^6*(M:ℝ)) with small|large
  · exact .start (Squared.small_ball s (Nat.le_floor
      (bound.trans (low_volume highM ha big small))))
  obtain ⟨i,lo,hi⟩ := choose_level highM large
  have fit := scale_fit big highM lo
  have lt := exchange highM hu (log_nonneg big) hi
  have pos : 0 < (((baseAt M i)^(weight u i):ℕ):ℝ) := by unfold baseAt; positivity
  have ball := Nat.cast_lt.mp (bound.trans_lt ((lt_log_iff_exp_lt pos).mp lt))
  have chain := h i S s ((card_at s fit).trans_lt ball)
  have p : 0 < baseAt M i := by unfold baseAt; positivity
  exact chain.mono (pow_subset_pow_right s.unit
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right p (by decide : 5020 ≤ 5021))).trans fit))

end Fractional

end BGT.Gap.Power
