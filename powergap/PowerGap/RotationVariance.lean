/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuarterTurn

/-! Compare two coupled Gaussian inputs by inserting one independent vector. No smoothness beyond a continuous bounded choice of supporting vector is required. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {f : F → F} {p : F → ℝ} {u v : ℝ}

theorem rotate_first (U : Rot F) :
    MeasurePreserving (fun z => (U z.1,z.2)) (twins F) (twins F) := by
  refine ⟨by fun_prop,?_⟩
  have e := Measure.map_prod_map (stdGaussian F) (stdGaussian F)
    U.continuous.measurable measurable_id
  rw [stdGaussian_map,Measure.map_id] at e
  exact e.symm

theorem path_average [Nontrivial F] (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (∫ z, pathScore f ((Real.pi/2)/dR F) (finrank ℝ F) z ∂twins F) ≤ 80 :=
  (path_cost c b _ _).trans (path_finish dR_one (mul_div_cancel₀ _ dR_pos.ne'))

omit [MeasurableSpace F] [BorelSpace F] in
theorem path_majorant [Nontrivial F] (b : ∀ g, ‖f g‖ ≤ 1)
    (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) (U : Rot F) (z : F × F) :
    (p (U z.1)-p z.1)^2 ≤
      2*(pathScore f ((Real.pi/2)/dR F) (finrank ℝ F) (U z.1,z.2) +
        pathScore f ((Real.pi/2)/dR F) (finrank ℝ F) z) := by
  have e : (finrank ℝ F : ℝ)*((Real.pi/2)/dR F) = Real.pi/2 :=
    mul_div_cancel₀ _ dR_pos.ne'
  linarith only [path_bound b h e z,path_bound b h e (U z.1,z.2),
    sq_nonneg (p (U z.1)+p z.1-2*p z.2)]

theorem rotation_variance [Nontrivial F] (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (d : Continuous p) (h : ∀ g k, ⟪f g,k-g⟫ ≤ p k-p g) (U : Rot F) :
    Integrable (fun g => (p (U g)-p g)^2) (stdGaussian F) ∧
    (∫ g, (p (U g)-p g)^2 ∂stdGaussian F) ≤ 320 := by
  let Y (g : F) := (p (U g)-p g)^2
  have v : Continuous Y := by unfold Y; fun_prop
  have a := path_int c b ((Real.pi/2)/dR F) (finrank ℝ F)
  have m := pull_int (rotate_first U) a
  have j := (int_add m a).const_mul 2
  have y : Integrable (fun z => Y z.1) (twins F) := by
    refine j.mono' (v.comp continuous_fst).aestronglyMeasurable (.of_forall fun z => ?_)
    change ‖(p (U z.1)-p z.1)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact path_majorant b h U z
  constructor
  · have t := (integrable_map_measure (μ := twins F) (f := Prod.fst)
      v.aestronglyMeasurable measurable_fst.aemeasurable).mpr y
    rwa [twins_fst.map_eq] at t
  · change (∫ g, Y g ∂stdGaussian F) ≤ _
    rw [← pull_cont twins_fst v]
    refine (integral_mono y j (path_majorant b h U)).trans ?_
    rw [integral_const_mul,integral_add m a,pull_avg (rotate_first U) a]
    linarith only [path_average c b]

end Sketch
end BGT.Gap.Power.Rotations
