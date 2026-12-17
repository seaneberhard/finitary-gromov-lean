/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Iteration
public import PowerGap.Certificate

/-! Passing from the geometric sequence of logarithmic radii to every
real radius. The same coefficient works in the short-series and
growth conclusions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {M K i : ℕ} {R α x : ℝ}

def coefficient (M : ℕ) (α : ℝ) := (M:ℝ) / (100 * (10^10*(M:ℝ))^α)

theorem coefficient_pos (high : 100 ≤ M) (α : ℝ) : 0 < coefficient M α := by
  have a : 0 < M := by omega
  unfold coefficient
  positivity

theorem coefficient_small (high : 100 ≤ M) (ha : 1 ≤ α) :
    coefficient M α ≤ 1/10^12 := by
  have a : (100:ℝ) ≤ M := by exact_mod_cast high
  have p : 0 < (M:ℝ) := by linarith
  have q := rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 10^10*M) ha
  rw [rpow_one] at q
  unfold coefficient
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [q]

theorem coefficient_at (high : 100 ≤ M) (α : ℝ) :
    coefficient M α * (10^10*(M:ℝ))^α = (M:ℝ)/100 := by
  have a : 0 < M := by omega
  unfold coefficient
  field_simp

theorem low_volume (high : 100 ≤ M) (ha : 1 ≤ α) (big : 1 ≤ R)
    (small : log R ≤ 10^6*(M:ℝ)) :
    exp (coefficient M α * (log R)^α) ≤ tenth R := by
  have m : 0 < M := by omega
  have p0 : 0 < (M:ℝ) := by positivity
  have p := log_nonneg big
  rw [← le_log_iff_exp_le (zero_lt_one.trans_le (tenth_one big)),tenth_log big]
  have d : coefficient M α * (10^10*(M:ℝ))^(α-1) ≤ 1/10 := by
    rw [rpow_sub_one (by positivity : 10^10*(M:ℝ) ≠ 0),← mul_div_assoc,coefficient_at high]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e := (mul_le_mul_of_nonneg_left
    (rpow_le_rpow p (show log R ≤ 10^10*(M:ℝ) by linarith) (sub_nonneg.mpr ha))
      (coefficient_pos high α).le).trans d
  have u := mul_le_mul_of_nonneg_right e p
  have eq : (log R)^(α-1) * log R = (log R)^α := by
    simpa only [sub_add_cancel,rpow_one] using
      (rpow_add_of_nonneg p (sub_nonneg.mpr ha) zero_le_one).symm
  rwa [mul_assoc,eq] at u

theorem choose_level (high : 100 ≤ M) (big : 10^6*(M:ℝ) ≤ x) :
    ∃ i, 10^6*(level M i:ℝ) ≤ x ∧ x < 10^10*(level M i:ℝ) := by
  classical
  have p : 0 < M := by omega
  have ex : ∃ i, x < 10^6*(level M i:ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt x
    have r : j ≤ level M j :=
      (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 10000) j).trans
        (Nat.le_mul_of_pos_left _ p))
    exact ⟨j,hj.trans_le ((Nat.cast_le.mpr r).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)))⟩
  have e := Nat.find_spec ex
  have z : Nat.find ex ≠ 0 := by
    intro eq
    rw [eq,level,pow_zero,mul_one] at e
    exact big.not_gt e
  let i := Nat.find ex - 1
  refine ⟨i,le_of_not_gt (Nat.find_min ex (by unfold i; omega)),?_⟩
  have h : Nat.find ex = i+1 := by unfold i; omega
  rw [h,level_step] at e
  push_cast at e
  linarith only [e]

theorem scale_fit (big : 1 ≤ R) (high : 100 ≤ M)
    (lower : 10^6*(level M i:ℝ) ≤ log R) :
    2*baseAt M i^5021 ≤ ⌊tenth R⌋₊ := by
  apply Nat.le_floor
  have p := zero_lt_one.trans_le (tenth_one big)
  have q : 100 ≤ (level M i:ℝ) := by exact_mod_cast level_high i high
  unfold baseAt
  push_cast
  rw [← log_le_log_iff (by positivity) p,tenth_log big,
    log_mul (by norm_num) (by positivity),log_pow,log_pow]
  push_cast
  have a : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [a,q,lower,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (level M i))]

end BGT.Gap.Power
