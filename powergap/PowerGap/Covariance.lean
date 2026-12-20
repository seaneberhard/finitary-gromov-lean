/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ResidualMoment

/-! Second moments as Hilbert tensors. A unit-ball valued continuous map needs no integrability assumption beyond continuity. -/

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

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable {f₁ f₂ : F → F}

def moment (f : F → F) := ∫ g, dyad (f g) ∂stdGaussian F

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem dyad_cont : Continuous (dyad (F := F)) := by
  unfold dyad
  fun_prop

theorem dyad_int (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => dyad (f g)) (stdGaussian F) :=
  unit_integrable (dyad_cont.comp hf).aestronglyMeasurable (fun g => dyad_le (b g))

omit [BorelSpace F] in
theorem moment_bound (b : ∀ g, ‖f g‖ ≤ 1) : ‖moment f‖ ≤ 1 :=
  integral_uniform (fun g => dyad_le (b g))

theorem moment_eq (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (z : F) :
    ⟪moment f,dyad z⟫ = ∫ g, ⟪f g,z⟫^2 ∂stdGaussian F := by
  unfold moment
  rw [inner_avg (dyad_int hf b)]
  simp only [dyad_inner]

theorem moment_length (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    ⟪moment f,vec (1 : F →L[ℝ] F)⟫ = ∫ g, ‖f g‖^2 ∂stdGaussian F := by
  unfold moment
  rw [inner_avg (dyad_int hf b)]
  simp only [dyad_id]

theorem moment_test (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (z : F) :
    ⟪mat (moment f) z,z⟫ = ∫ g, ⟪f g,z⟫^2 ∂stdGaussian F := by
  rw [mat_inner]
  exact moment_eq hf b z

theorem moment_psd (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (z : F) :
    0 ≤ ⟪mat (moment f) z,z⟫ := by
  rw [moment_test hf b]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem moment_symmetric (hf : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (mat (moment f)).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪mat (moment f) x,y⟫ = ⟪x,mat (moment f) y⟫
  rw [real_inner_comm _ x,mat_inner,mat_inner,moment,inner_avg (dyad_int hf b),
    inner_avg (dyad_int hf b)]
  simp only [dyad,inner_tmul,mul_comm]

end Sketch
end BGT.Gap.Power.Rotations
