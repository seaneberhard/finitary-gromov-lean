/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StablePowers
public import PowerGap.ScoreRoom

/-! Select a power whose mean square costs at most a small fixed power of the base relative to its first trace. -/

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

theorem balanced_trace (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : t^(2*B+3) ≤ M) (ms : M ≤ t^1100362)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^1100362 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^1100362 → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^1100362 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(2*v) < localOrder A M k ∧
      ∑ j ∈ range (t^(2*v)), W (k*(j+1))^2 ≤ (t:ℝ)^315 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp := (pow_pos p _).trans_le room
  have init : (t:ℝ)^3 ≤ quality A W M 1 := by
    rw [quality,initial_order clear]
    exact score_lower big room start
  have two : (2:ℝ) < (t:ℝ)^3 :=
    tp.trans_le (by simpa only [pow_one] using pow_le_pow_right₀ tp' (show (1:ℕ) ≤ 3 by decide))
  have cap (i : ℕ) : quality A W M i ≤ (t:ℝ)^1100362 :=
    (quality_le _ _ _ _ (unit i).1 (unit i).2).trans (by exact_mod_cast ms)
  obtain ⟨k,kp,km,h,gain⟩ := local_maximum (by omega : 2 ≤ t) mp
    (one_lt_two.trans (two.trans_le init)) cap
  have a := init.trans h
  have r : 2 < localOrder A M k := by
    have z := (two.trans_le a).trans_le
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (unit k).1 (unit k).2 (n := 2)))
    exact_mod_cast z
  have one := local_clear (by decide : 0 < 1) (show 1 < localOrder A M k by omega)
  have small := low k kp km (by simpa using one) (local_clear (by decide) r)
  have large : ((t:ℝ)^B)⁻¹ ≤ W k := by
    rw [quality,initial_order clear] at h
    exact score_floor mp (local_bound A M k) (unit k).1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) start 2)
        (by positivity)).trans h)
  obtain ⟨v,iv,vb,vlo,vhi⟩ := choose_exponent tp' ib large small
  have vp : 0 < v := by omega
  have b := score_room big vp (unit k).1 vhi a
  refine ⟨k,kp,km,v,iv,vb,vlo,b,?_⟩
  have rm := local_bound A M k
  exact (stable_powers big scale mp ms (by omega : t^(2*v) ≤ M)
    (step k kp km) gain).trans (weighted_cost big vp (unit k).1 vhi)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
