/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AverageLoss

/-! Rescale the transverse residual before measuring its energy. A small capped loss forces the original pointwise hit at the full angular accuracy. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def cappedLoss (t : ℕ) (g y : F) :=
  power t 12880 * (1-‖y‖^2) + ‖radial (invPower t 6440) (offAxis g y)‖^2

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem capped_pos (big : 6000001 ≤ t) (g : F) (w : ‖y‖ ≤ 1) :
    0 ≤ cappedLoss t g y :=
  add_nonneg (mul_nonneg (power_pos big _).le
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) w))) (sq_nonneg _)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem radial_recover (big : 6000001 ≤ t) (g : F) (h : ‖radial (invPower t 6440) g‖^2 < 1) :
    ‖g‖^2 ≤ invPower t 12880 := by
  have p := invPower_pos big 6440
  have a : ‖g‖ ≤ invPower t 6440 := by
    by_contra! e
    rw [radial_norm p,max_eq_right e.le,div_self (p.trans e).ne',one_pow] at h
    exact lt_irrefl _ h
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans_eq ?_
  rw [sq,invPower_mul]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem capped_hit (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F) (hx : ‖x‖ = 1)
    (eq : y = bary ν x) (low : cappedLoss t g y ≤ invPower t 1) :
    ∃ i ∈ ν.atoms, ∃ a : ℝ, ‖i.2 x-a • g‖ ≤ testBias t/16 ∧
      |a| * capHeight t < testBias t/16 := by
  obtain ⟨i,h,e⟩ := bary_hit ν hx
  rw [← eq] at e
  have w : ‖y‖ ≤ 1 := eq ▸ bary_le _ hx.le
  have u := low.trans_lt ((invPower_tiny big (by decide : 1 ≤ 1)).trans_lt (by norm_num : (1:ℝ)/6000001 < 1))
  have p := power_pos big 12880
  have q := mul_nonneg p.le (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) w (n := 2)))
  have z := invPower_mono big (by decide : 12880 ≤ 12880)
  unfold cappedLoss at u
  refine ⟨i,h,offAxis_hit big dim (e.trans (le_trans ?_ z))
    ((radial_recover big _ ?_).trans z) w⟩
  · rw [invPower,← one_div,le_div_iff₀ p,mul_comm]
    exact ((le_add_of_nonneg_right (sq_nonneg _)).trans u.le)
  · exact lt_of_le_of_lt (le_add_of_nonneg_left q) u

variable [Nontrivial F]

theorem capped_integrable (big : 6000001 ≤ t) (hf : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => cappedLoss t g (f g)) (stdGaussian F) := by
  have a : Continuous (fun g => cappedLoss t g (f g)) := by
    have e := (radial_cont (invPower_pos big 6440)).comp (offAxis_cont hf)
    exact (continuous_const.mul (continuous_const.sub (hf.norm.pow 2))).add (e.norm.pow 2)
  refine (integrable_const (power t 12880+1)).mono' a.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (capped_pos big g (w g))]
  exact add_le_add (mul_le_of_le_one_right (power_pos big _).le (sub_le_self _ (sq_nonneg _)))
    (pow_le_one₀ (norm_nonneg _) (radial_small (invPower_pos big _) _))

variable [DecidableEq (Rot F)]

theorem capped_reach (dim : t^293598 ≤ finrank ℝ F) (hx : ‖x‖ = 1)
    (h : WeakLaw big k P ν) (f : F → F) (hf : Continuous f)
    (atoms : ∀ g, ∃ μ : Law F, μ.atoms ⊆ ν.atoms ∧ f g = bary μ x)
    (mean : (∫ g, cappedLoss t g (f g) ∂stdGaussian F) ≤ invPower t 2) :
    GaussianReach big k P x := by
  have w (g) : ‖f g‖ ≤ 1 := by
    obtain ⟨μ,_,e⟩ := atoms g
    rw [e]
    exact bary_le _ hx.le
  obtain ⟨q,a,y⟩ := h.words
  have p := invPower_pos big 1
  refine ⟨q,a,fun g => cappedLoss t g (f g) / invPower t 1,
    fun g => div_nonneg (capped_pos big g (w g)) p.le, (capped_integrable big hf w).div_const _,?_,?_⟩
  · rw [integral_div,div_le_div_iff₀ p (by norm_num : (0:ℝ) < 4),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left mean (by norm_num : (0:ℝ) ≤ 4)).trans
      (invPower_gain big (by decide) (by norm_num))
  · intro g l
    obtain ⟨μ,u,e⟩ := atoms g
    obtain ⟨i,r,b⟩ := capped_hit big dim hx e ((div_le_one p).mp l)
    exact ⟨i.2,y i (u r),b⟩

end Sketch
end BGT.Gap.Power.Rotations
