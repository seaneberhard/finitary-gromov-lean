/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CapOverlap

/-! Integrating the overlap estimate gives a finite spherical code bound with explicit constants. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory Metric
open scoped ENNReal
variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v z : E} {a θ : ℝ} {s : Finset I} {f : I → E}

variable [FiniteDimensional ℝ E]

section
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem SmallAngles.volume (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ) :
    ∑ i ∈ s, μ.real (traceCap a (f i)) ≤
      μ.real (Metric.ball (0:E) (capRadius a)) * θ⁻¹ := by
  let g := fun i => (traceCap a (f i)).indicator (1 : E → ℝ)
  let z := (Metric.ball (0:E) (capRadius a)).indicator (fun _ => θ⁻¹)
  have ig (i : I) (_ : i ∈ s) : Integrable (g i) μ :=
    (integrable_indicator_iff (measurable_traceCap _ _)).mpr
      (integrableOn_const (cap_finite μ _ _))
  have iz : Integrable z μ := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have l : (∫ x, ∑ i ∈ s, g i x ∂μ) ≤ ∫ x, z x ∂μ :=
    integral_mono (integrable_finsetSum s ig) iz (h.indicator p e r b)
  rw [integral_finsetSum _ ig] at l
  simpa only [g,z,integral_indicator_one (measurable_traceCap _ _),
    integral_indicator_const _ measurableSet_ball,smul_eq_mul] using l

theorem radius_volume (a : ℝ) :
    μ.real (Metric.ball (0:E) (capRadius a)) =
      (capRadius a)^(finrank ℝ E) * μ.real (Metric.ball (0:E) 1) := by
  have e := μ.addHaar_ball_mul_of_pos (0:E) (zero_lt_one.trans_le (cap_radius_ge a)) 1
  rw [mul_one] at e
  rw [Measure.real_def,e,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (pow_nonneg (zero_le_one.trans (cap_radius_ge a)) _),Measure.real_def]

theorem SmallAngles.integrated (h : SmallAngles s f θ) (p : 0 < θ)
    (e : θ ≤ 1/100) (r : 0 ≤ a) (b : a^2 = 16*θ) :
    (s.card:ℝ)*μ.real (Metric.ball (0:E) 1) ≤
      3 * (μ.real (Metric.ball (0:E) (capRadius a)) * θ⁻¹) := by
  have v := h.volume μ p e r b
  have w := h.neg.volume μ p e r b
  have m := sum_le_sum (s := s) (fun i hi => cap_lower μ r (h.1 i hi))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at m
  linarith only [v,w,m]
end

theorem SmallAngles.card (h : SmallAngles s f θ) (p : 0 < θ) (e : θ ≤ 1/100) :
    (s.card:ℝ) ≤ 3 * θ⁻¹ * (1+64*θ)^(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let a := 4*√θ
  have b : a^2 = 16*θ := by unfold a; rw [mul_pow,Real.sq_sqrt p.le]; norm_num
  have m := h.integrated μ p e (by positivity) b
  rw [radius_volume,capRadius,b,← mul_assoc (4:ℝ),show (4:ℝ)*16 = 64 by norm_num] at m
  apply le_of_mul_le_mul_right _ (show 0 < μ.real (Metric.ball (0:E) 1) from
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne)
  exact m.trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
