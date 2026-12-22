/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PowerQuiet

/-! The moment cutoff may be chosen independently of the trace exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical
namespace Spectrum
variable {t M B I L : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}
set_option exponentiation.threshold 25000000

theorem clipped_trace (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (lo : 0 < I) (ib : I ≤ B)
    (room : 2*t^L < M) (ms : M ≤ t^792361)
    (unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (start : ((t:ℝ)^B)⁻¹ ≤ W 1)
    (clear : ∀ j, 0 < j → j ≤ M → ¬ A j)
    (step : ∀ k, 0 < k → k ≤ M^792362 →
      ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (low : ∀ k, 0 < k → k ≤ M^792362 → ¬ A k → ¬ A (k*2) →
      W k ≤ ((t:ℝ)^I)⁻¹) :
    ∃ k, 0 < k ∧ k ≤ M^792362 ∧ ∃ v, I ≤ v ∧ v ≤ B ∧
      ((t:ℝ)^v)⁻¹ ≤ W k ∧ 2*t^(min (2*v) L) < localOrder A M k ∧
      ∑ j ∈ range (t^(min (2*v) L)), W (k*(j+1))^2 ≤ (t:ℝ)^315 := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have tp' : 1 ≤ (t:ℝ) := one_le_two.trans tp.le
  have p : 0 < t := by omega
  have mp : 0 < M := by omega
  have top := ms.trans (Nat.pow_le_pow_right p (by decide : 792361 ≤ 792362))
  by_cases high : ∃ j, 0 < j ∧ j ≤ M ∧ (t:ℝ)^3 ≤ quality A W M j
  case neg =>
    have l := Nat.pow_le_pow_right p (min_le_right (2*B) L)
    have one : 1 ≤ M^792362 := one_le_pow₀ mp
    refine ⟨1,by decide,one,B,ib,le_rfl,start,?_,?_⟩
    · rw [initial_order clear]
      omega
    have g (j : ℕ) (h : 0 < j) (x : j ≤ M) : quality A W M j ≤ (t:ℝ)^3 :=
      le_of_not_ge (fun z => high ⟨j,h,x,z⟩)
    exact quiet_powers big scale mp top (by omega) clear (step 1 (by decide) one) g
  have two : (2:ℝ) < (t:ℝ)^3 :=
    tp.trans_le (by simpa only [pow_one] using pow_le_pow_right₀ tp' (show (1:ℕ) ≤ 3 by decide))
  obtain ⟨k,kp,km,h,a,gain⟩ := loud_quality big mp ms unit high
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
  have w := Nat.pow_le_pow_right p (min_le_left (2*v) L)
  refine ⟨k,kp,km,v,iv,vb,vlo,by omega,?_⟩
  have rm := local_bound A M k
  have y := stable_powers big scale mp top
    (show t^(min (2*v) L) ≤ M by omega) (step k kp km) gain
  refine y.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w)
    (by positivity)).trans (weighted_cost big vp (unit k).1 vhi))

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
