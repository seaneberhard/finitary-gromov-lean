/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Saving
public import PowerGap.Upgrade

/-! The precise exponent that would follow from RotationSaving. This file does not discharge that estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u

/-- The geometric ratio for a single increment of K. -/
def gain : ℝ := 1 + log 10001 / log 10000

theorem gain_gt : 2 < gain := by
  have a := log_pos (by norm_num : (1:ℝ) < 10000)
  have b := log_lt_log (by norm_num : (0:ℝ) < 10000) (by norm_num : (10000:ℝ) < 10001)
  unfold gain
  linarith only [(one_lt_div a).mpr b]

theorem gain_le : gain ≤ 3 := by
  have a := log_pos (by norm_num : (1:ℝ) < 10000)
  have b := log_le_log (by norm_num : (0:ℝ) < 10001)
    (by norm_num : (10001:ℝ) ≤ 10000^2)
  rw [log_pow,Nat.cast_ofNat] at b
  unfold gain
  linarith only [(div_le_iff₀ a).mpr b]

theorem gain_ratio : (10000:ℝ)^gain = 10000 * (10001:ℝ) := by
  have a := log_pos (by norm_num : (1:ℝ) < 10000)
  rw [gain,rpow_add (by norm_num),rpow_one,rpow_def_of_pos (by norm_num),
    mul_comm (log 10000),div_mul_cancel₀ _ a.ne',exp_log (by norm_num)]

/-- Conditional conclusion for the proposed rotation estimate. -/
theorem gain_of_rotations (h : RotationSaving) :
    ∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c := by
  obtain ⟨M,high,seq⟩ := h.levels
  have ha : 1 ≤ gain := by linarith only [gain_gt]
  have rat : (10000:ℝ)^gain ≤ 10000*(↑(10001:ℕ):ℝ) := by
    rw [gain_ratio,Nat.cast_ofNat]
  have e : Certificate.{u} gain (coefficient M gain) :=
    seq.certificate high ha (by linarith only [gain_le]) rat
  refine ⟨_, fun α pos le => e.lower ?_ pos le⟩
  exact (coefficient_small high ha).trans_lt (by norm_num)

end BGT.Gap.Power
