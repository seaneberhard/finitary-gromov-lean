/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Slots

/-! The exponent delivered by a matrix estimate. At successive levels
the logarithm of the radius gains a factor 10000 and k gains K. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

set_option exponentiation.threshold 25000000

variable {M K i : ℕ} {R α x : ℝ}

theorem power_exchange (high : 100 ≤ M) (ha : 1 ≤ α)
    (ratio : (10000:ℝ)^α ≤ 10000*K) (nn : 0 ≤ x)
    (upper : x < 10^10*(level M i:ℝ)) :
    coefficient M α * x^α < log (((baseAt M i)^(K^i):ℕ):ℝ) := by
  have mp : 0 < M := by omega
  have p : 0 < α := by linarith
  have u : x < (10^10*(M:ℝ))*10000^i := by
    unfold level at upper
    push_cast at upper
    rwa [mul_assoc]
  have logtwo : (1:ℝ)/100 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ < coefficient M α * ((10^10*(M:ℝ))*10000^i)^α :=
      mul_lt_mul_of_pos_left (rpow_lt_rpow nn u p) (coefficient_pos high _)
    _ = (M:ℝ)/100 * ((10000:ℝ)^α)^i := by
      rw [mul_rpow (by positivity) (by positivity),← mul_assoc,coefficient_at high,
        ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10000),mul_comm (i:ℝ),rpow_mul_natCast (by norm_num)]
    _ ≤ (M:ℝ)/100 * (10000*K)^i := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ratio i) (by positivity)
    _ = ((K^i:ℕ):ℝ)*((level M i:ℝ)*(1/100)) := by
      unfold level
      push_cast
      rw [mul_pow]
      ring
    _ ≤ ((K^i:ℕ):ℝ)*((level M i:ℝ)*log 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by
      unfold baseAt
      simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]

/-- The induction data needed for the passage to real radii. -/
def Sequence (M K : ℕ) : Prop := ∀ i : ℕ, Criterion (baseAt M i) (K^i)

theorem Sequence.common (h : Sequence M K) (high : 100 ≤ M)
    (ha : 1 ≤ α)
    (ratio : (10000:ℝ)^α ≤ 10000*K) (big : 1 ≤ R) :
    Common ⌊R⌋₊ ⌊tenth R⌋₊ (coefficient M α * (log R)^α) := by
  intro G _ _ S s top size
  have bound := (Nat.cast_le (α := ℝ) |>.mpr
    (card_at s (Nat.floor_mono (tenth_le big)))).trans size
  apply series_of_short
  rw [← top]
  rcases le_total (log R) (10^6*(M:ℝ)) with small|large
  · exact .start (Squared.small_ball s (Nat.le_floor
      (bound.trans (low_volume high ha big small))))
  obtain ⟨i,lo,hi⟩ := choose_level high large
  have fit := scale_fit big high lo
  have lt := power_exchange high ha ratio (log_nonneg big) hi
  have pos : 0 < (((baseAt M i)^(K^i):ℕ):ℝ) := by unfold baseAt; positivity
  have ball := Nat.cast_lt.mp (bound.trans_lt ((lt_log_iff_exp_lt pos).mp lt))
  have chain := h i S s ((card_at s fit).trans_lt ball)
  have p : 0 < baseAt M i := by unfold baseAt; positivity
  exact chain.mono (pow_subset_pow_right s.unit
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right p (by decide : 5020 ≤ 5021))).trans fit))

theorem MatrixBound.common (h : MatrixBound M K) (high : 100 ≤ M)
    (kp : 0 < K) (cap : K ≤ 10000^3) (ha : 1 ≤ α)
    (ratio : (10000:ℝ)^α ≤ 10000*K) (big : 1 ≤ R) :
    Common ⌊R⌋₊ ⌊tenth R⌋₊ (coefficient M α * (log R)^α) :=
  Sequence.common (fun i => h.iterate high kp cap i) high ha ratio big

end BGT.Gap.Power
