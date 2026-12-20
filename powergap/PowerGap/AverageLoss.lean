/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanHit

/-! A sufficient mean-loss bound for a single Gaussian test, including the exact numerical tolerance. -/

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

variable [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace F] [BorelSpace F] in
theorem offAxis_cont (hf : Continuous f) : Continuous (fun g => offAxis g (f g)) := by
  have e := radial_cont (F := F) (Real.sqrt_pos.mpr (dR_pos (E := F)))
  unfold offAxis away
  exact hf.sub ((hf.inner e).smul e)

omit [MeasurableSpace F] [BorelSpace F] in
theorem loss_le (g : F) (y : F) : lossAt g y ≤ 1 := by
  unfold lossAt
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (offAxis_small g y) 2]

omit [MeasurableSpace F] [BorelSpace F] in
theorem loss_cont (hf : Continuous f) : Continuous (fun g => lossAt g (f g)) := by
  have e := offAxis_cont hf
  unfold lossAt
  fun_prop

theorem loss_integrable (hf : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => lossAt g (f g)) (stdGaussian F) := by
  refine (integrable_const (1:ℝ)).mono' (loss_cont hf).aestronglyMeasurable
    (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (loss_nonneg g (w g))]
  exact loss_le _ _

variable [DecidableEq (Rot F)]

theorem loss_reach (dim : t^293598 ≤ finrank ℝ F) (hx : ‖x‖ = 1)
    (h : WeakLaw big k P ν) (f : F → F) (hf : Continuous f)
    (atoms : ∀ g, ∃ μ : Law F, μ.atoms ⊆ ν.atoms ∧ f g = bary μ x)
    (mean : (∫ g, lossAt g (f g) ∂stdGaussian F) ≤ invPower t 12881) :
    GaussianReach big k P x := by
  have w (g) : ‖f g‖ ≤ 1 := by
    obtain ⟨μ,_,e⟩ := atoms g
    rw [e]
    exact bary_le _ hx.le
  obtain ⟨q,a,y⟩ := h.words
  have p := invPower_pos big 12880
  refine ⟨q,a,fun g => lossAt g (f g) / invPower t 12880,
    fun g => div_nonneg (loss_nonneg g (w g)) p.le, (loss_integrable hf w).div_const _,?_,?_⟩
  · rw [integral_div,div_le_div_iff₀ p (by norm_num : (0:ℝ) < 4),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left mean (by norm_num : (0:ℝ) ≤ 4)).trans
      (invPower_gain big (by decide) (by norm_num))
  · intro g l
    obtain ⟨μ,u,e⟩ := atoms g
    obtain ⟨i,r,b⟩ := loss_hit big dim hx e ((div_le_one p).mp l)
    exact ⟨i.2,y i (u r),b⟩

end Sketch
end BGT.Gap.Power.Rotations
