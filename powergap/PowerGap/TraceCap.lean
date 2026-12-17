/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BiasedWord

/-! An elementary slab translation gives the needed lower bound for small caps, without a formula for spherical volume. -/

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

def capRadius (a : ℝ) := 1+4*a^2

def traceCap (a : ℝ) (u : E) : Set E :=
  Metric.ball (0:E) (capRadius a) ∩ {z | a ≤ ⟪z,u⟫}

theorem cap_radius_ge (a : ℝ) : 1 ≤ capRadius a := by
  unfold capRadius
  linarith only [sq_nonneg a]

theorem unit_cap (p : 0 ≤ a) (x : ‖u‖ = 1) :
    Metric.ball (0:E) 1 ⊆ (traceCap a u ∪ traceCap a (-u)) ∪
      ((fun z => z + (2*a) • u) ⁻¹' traceCap a u) := by
  intro z hz
  have inside := Metric.ball_subset_ball (cap_radius_ge a) hz
  by_cases h : a ≤ ⟪z,u⟫
  · exact Or.inl (Or.inl ⟨inside,h⟩)
  by_cases g : a ≤ ⟪z,-u⟫
  · exact Or.inl (Or.inr ⟨inside,g⟩)
  rw [inner_neg_right] at g
  refine Or.inr ⟨?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right]
    rw [Metric.mem_ball,dist_zero_right] at hz
    apply lt_of_pow_lt_pow_left₀ 2 (zero_le_one.trans (cap_radius_ge a))
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,x,
      mul_one,sq_abs,capRadius]
    have b := mul_le_mul_of_nonneg_left (le_of_not_ge h) p
    nlinarith [norm_nonneg z,sq_nonneg (a^2)]
  change a ≤ ⟪z + (2*a) • u,u⟫
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,x]
  linarith

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_traceCap (a : ℝ) (u : E) : MeasurableSet (traceCap a u) :=
  measurableSet_ball.inter (measurableSet_le measurable_const
    (continuous_id.inner continuous_const).measurable)

variable [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
theorem cap_finite (a : ℝ) (u : E) : μ (traceCap a u) ≠ ⊤ :=
  ne_of_lt ((measure_mono (Set.inter_subset_left (s := Metric.ball (0:E) (capRadius a))
    (t := {z | a ≤ ⟪z,u⟫}))).trans_lt measure_ball_lt_top)

theorem cap_lower (p : 0 ≤ a) (x : ‖u‖ = 1) :
    μ.real (Metric.ball (0:E) 1) ≤ (μ.real (traceCap a u) + μ.real (traceCap a (-u))) +
      μ.real (traceCap a u) := by
  have fr : μ ((fun z => z + (2*a) • u) ⁻¹' traceCap a u) ≠ ⊤ := by
    rw [measure_preimage_add_right]; exact cap_finite _ _ _
  have m := measureReal_mono (μ := μ) (unit_cap p x)
    (measure_union_ne_top (measure_union_ne_top (cap_finite _ _ _) (cap_finite _ _ _)) fr)
  have e := m.trans (measureReal_union_le _ _)
  rw [Measure.real_def _ (_ ⁻¹' _),measure_preimage_add_right] at e
  exact e.trans (add_le_add_left (measureReal_union_le _ _) _)

end Sketch
end BGT.Gap.Power.Rotations
