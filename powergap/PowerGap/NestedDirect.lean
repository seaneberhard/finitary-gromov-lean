/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NestedScale
public import PowerGap.PaceOrbitExclusion
public import PowerGap.RangeTwoScale
public import PowerGap.ShorterOrbitExclusion
public import PowerGap.RangeThreeScale
public import PowerGap.ClosingOrbitExclusion
public import PowerGap.RangeFourScale
public import PowerGap.NarrowOrbitExclusion
public import PowerGap.RangeFiveScale
public import PowerGap.TightEndOrbitExclusion
public import PowerGap.RangeSixScale
public import PowerGap.FasterOrbitExclusion
public import PowerGap.RangeSevenScale
public import PowerGap.SuccinctOrbitExclusion
public import PowerGap.SwiftScale
public import PowerGap.ShiftedOrbitExclusion
public import PowerGap.SmallInitial

/-! A packing estimate on a second scale, proved independently using the
projection argument. Its horizon is chosen before passing to finer covers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
namespace Sketch
set_option exponentiation.threshold 25000000

theorem pilot_scale {u : ℕ} (base : divisorBase ≤ u) : NestedScale u := by
  have ha : 24 ≤ Pace.Sketch.primeCutoff := by
    rw [Pace.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Pace.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Pace.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
  have start : 2*5030004+1 ≤ Pace.Sketch.divisorBase ∧ Pace.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Pace.Sketch.divisorBase_eq,divisorBase_eq]
    exact cutoff_power ha hb
  apply nested_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Pace.Sketch.uniform_packing h hx le_rfl W B

theorem range_two_law {u : ℕ} (base : divisorBase ≤ u) : RangeTwoScale u := by
  have ha : 24 ≤ Shorter.Sketch.primeCutoff := by
    rw [Shorter.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Shorter.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Shorter.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5047004+1 ≤ Shorter.Sketch.divisorBase ∧ Shorter.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Shorter.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_two_cutoff_power ha hb
  apply range_two_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Shorter.Sketch.uniform_packing h hx le_rfl W B

theorem range_three_law {u : ℕ} (base : divisorBase ≤ u) : RangeThreeScale u := by
  have ha : 24 ≤ Closing.Sketch.primeCutoff := by
    rw [Closing.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Closing.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Closing.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5064004+1 ≤ Closing.Sketch.divisorBase ∧ Closing.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Closing.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_three_cutoff_power ha hb
  apply range_three_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Closing.Sketch.uniform_packing h hx le_rfl W B

theorem range_four_law {u : ℕ} (base : divisorBase ≤ u) : RangeFourScale u := by
  have ha : 24 ≤ Narrow.Sketch.primeCutoff := by
    rw [Narrow.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Narrow.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Narrow.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5080004+1 ≤ Narrow.Sketch.divisorBase ∧ Narrow.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Narrow.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_four_cutoff_power ha hb
  apply range_four_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Narrow.Sketch.uniform_packing h hx le_rfl W B

theorem range_five_law {u : ℕ} (base : divisorBase ≤ u) : RangeFiveScale u := by
  have ha : 24 ≤ TightEnd.Sketch.primeCutoff := by
    rw [TightEnd.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*TightEnd.Sketch.primeCutoff ≤ primeCutoff := by
    rw [TightEnd.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5095004+1 ≤ TightEnd.Sketch.divisorBase ∧ TightEnd.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [TightEnd.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_five_cutoff_power ha hb
  apply range_five_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact TightEnd.Sketch.uniform_packing h hx le_rfl W B

theorem range_six_law {u : ℕ} (base : divisorBase ≤ u) : RangeSixScale u := by
  have ha : 24 ≤ Faster.Sketch.primeCutoff := by
    rw [Faster.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Faster.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Faster.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5110004+1 ≤ Faster.Sketch.divisorBase ∧ Faster.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Faster.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_six_cutoff_power ha hb
  apply range_six_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Faster.Sketch.uniform_packing h hx le_rfl W B

theorem range_seven_law {u : ℕ} (base : divisorBase ≤ u) : RangeSevenScale u := by
  have ha : 24 ≤ Succinct.Sketch.primeCutoff := by
    rw [Succinct.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Succinct.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Succinct.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5123004+1 ≤ Succinct.Sketch.divisorBase ∧ Succinct.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Succinct.Sketch.divisorBase_eq,divisorBase_eq]
    exact range_seven_cutoff_power ha hb
  apply range_seven_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Succinct.Sketch.uniform_packing h hx le_rfl W B

theorem swift_law {u : ℕ} (base : divisorBase ≤ u) : SwiftScale u := by
  have ha : 24 ≤ Shifted.Sketch.primeCutoff := by
    rw [Shifted.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Shifted.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Shifted.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have start : 2*5171004+1 ≤ Shifted.Sketch.divisorBase ∧ Shifted.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Shifted.Sketch.divisorBase_eq,divisorBase_eq]
    exact swift_cutoff_power ha hb
  apply swift_scale start.1 (start.2.trans base)
  intro v h x hx E _ _ _ _ W B
  exact Shifted.Sketch.uniform_packing h hx le_rfl W B

end Sketch
end BGT.Gap.Power.Rotations
