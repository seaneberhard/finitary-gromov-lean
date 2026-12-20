/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceClip
public import PowerGap.RootAverage

/-! Maximizing a clipped fourth power compensates for the square root of each common divisor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M B I : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

set_option exponentiation.threshold 25000000

theorem fourth_trace (big : 6000001 ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : t^(2*(2*B-I)+3) ≤ M) (ms : M ≤ t^1100362)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^1100362 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^1100362*(M*M) → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^1100362 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(2*v) < localOrder A M k ∧
      ∑ j ∈ range (t^(2*v)), W (k*(j+1))^2 ≤ (t:ℝ)^935 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp := (pow_pos p _).trans_le room
  have tp₀ := zero_lt_one.trans_le tp'
  let Z (k : ℕ) := clipSquare t I (W k)
  have clip (i) : 0 ≤ Z i ∧ Z i ≤ W i := clip_le tp₀ (unit i).1
  have entry := clip_start tp' ib start
  have init : (t:ℝ)^3 ≤ quality A Z M 1 := by
    rw [quality,initial_order clear]
    exact score_lower big room entry
  have two : (2:ℝ) < (t:ℝ)^3 :=
    tp.trans_le (by simpa only [pow_one] using pow_le_pow_right₀ tp' (show (1:ℕ) ≤ 3 by decide))
  have cap (i : ℕ) : quality A Z M i ≤ (t:ℝ)^1100362 :=
    (quality_le _ _ _ _ (clip i).1 ((clip i).2.trans (unit i).2)).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,h,gain⟩ := local_maximum (by omega : 2 ≤ t) mp
    (one_lt_two.trans (two.trans_le init)) cap
  have a := init.trans h
  have r : 2 < localOrder A M k := by
    have z := (two.trans_le a).trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ (clip k).1 ((clip k).2.trans (unit k).2) (n := 2)))
    exact_mod_cast z
  have small (j : ℕ) (jp : 0 < j) (l : 2*j < localOrder A M k) :
      W (k*j) ≤ ((t:ℝ)^I)⁻¹ := by
    have jm := local_bound A M k
    refine low _ (Nat.mul_pos kp jp)
      (Nat.mul_le_mul km ((by omega : j ≤ M).trans (Nat.le_mul_of_pos_right _ mp)))
      (local_clear (M := M) jp (by omega)) ?_
    rw [mul_assoc]
    exact local_clear (M := M) (by omega) (by omega)
  have one : W k ≤ ((t:ℝ)^I)⁻¹ := by simpa using small 1 (by decide) (by omega)
  have large : ((t:ℝ)^B)⁻¹ ≤ W k := by
    apply clip_floor tp₀ ib (unit k).1
    rw [quality,initial_order clear] at h
    exact score_floor mp (local_bound A M k) (clip k).1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) entry 2)
        (by positivity)).trans h)
  obtain ⟨v,iv,vb,vlo,vhi⟩ := choose_exponent tp' ib large one
  have vp : 0 < v := by omega
  have b := score_room big vp (clip k).1 ((clip k).2.trans vhi) a
  refine ⟨k,kp,km,v,iv,vb,vlo,b,?_⟩
  have rm := local_bound A M k
  have u := root_average big mp (ms.trans (Nat.pow_le_pow_right p (by decide : 1100362 ≤ 1100462)))
    (by omega : t^(2*v) ≤ M) (step k kp km) (clip k).1 gain
  apply le_of_mul_le_mul_left _ (pow_pos tp₀ I)
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range (t^(2*v)), Z (k*(j+1)) := by
      refine sum_congr rfl fun j hj => ?_
      have l := mem_range.mp hj
      simp only [Z,clipSquare]
      rw [min_eq_left (small (j+1) (by omega) (by omega))]
    _ ≤ _ := u.trans (by
      simp only [Z,clipSquare]
      rw [min_eq_left one,mul_left_comm ((t:ℝ)^933),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (root_tail big vp (unit k).1 vhi) (by positivity))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
