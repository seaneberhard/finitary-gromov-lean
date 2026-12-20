/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignedVariance

/-! Simultaneously bound the sampling error and the radius of the sample matrix. Both estimates have enough slack to use the elementary first moment method. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace TensorProduct
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {a b : ℝ}
  {t : ℕ}
set_option exponentiation.threshold 25000000

theorem joint_choice (p : 0 < a) (q : 0 < b) (m : Integrable f μ) (n : Integrable g μ)
    (u : ∀ x, 0 ≤ f x) (v : ∀ x, 0 ≤ g x)
    (z : (∫ x, f x ∂μ) ≤ a) (w : (∫ x, g x ∂μ) ≤ b) :
    ∃ x, f x ≤ 3*a ∧ g x ≤ 3*b := by
  have h : (∫ x, f x/a+g x/b ∂μ) ≤ 2 := by
    rw [integral_add (m.div_const _) (n.div_const _),integral_div,integral_div]
    linarith only [(div_le_one p).mpr z,(div_le_one q).mpr w]
  obtain ⟨x,l⟩ : ∃ x, f x/a+g x/b ≤ 3 := by
    by_contra! bad
    exact h.not_gt (lt_of_lt_of_le (by simpa using (by norm_num : (2:ℝ) < 3) :
      (2:ℝ) < ∫ _x, (3:ℝ) ∂μ) (integral_mono (integrable_const _)
        (int_add (m.div_const _) (n.div_const _)) (fun _ => (bad _).le)))
  exact ⟨x,(div_le_iff₀ p).mp ((le_add_of_nonneg_right (div_nonneg (v x) q.le)).trans l),
    (div_le_iff₀ q).mp ((le_add_of_nonneg_left (div_nonneg (u x) p.le)).trans l)⟩

theorem variance_budget (big : 6000001 ≤ t) (v : a ≤ invPower t 8503) :
    3*(invPower t 293589)^2+(invPower t 293589/2)*a ≤ invPower t 302091 := by
  have p := invPower_pos big 293589
  have h := mul_le_mul_of_nonneg_left v p.le
  rw [invPower_mul] at h
  rw [invPower_pow]
  have m := invPower_mono big (by decide : 293589+8503 ≤ 293589*2)
  linarith only [h,m,invPower_gain big (by decide : 302091 < 293589+8503)
    (by norm_num : (4:ℝ) ≤ 6000001),invPower_pos big (293589+8503)]

theorem matrix_size_budget (big : 6000001 ≤ t) (p : a^2 ≤ 3*power t 593589) :
    a ≤ power t 300000 := by
  refine le_of_sq_le_sq (p.trans ?_) (power_pos big _).le
  rw [power_pow]
  exact power_gain big (by decide) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
