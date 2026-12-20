/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedProbe

/-! The positive mixed covariance is an operator on the Hilbert space of matrices. Its quadratic form is the Gaussian probe test. -/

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

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F}

abbrev Plane (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] := F ⊗[ℝ] F

def tandem (f : F → F) (g : F) := f g ⊗ₜ[ℝ] g

def mixed (f : F → F) := ∫ g, dyad (tandem f g) ∂stdGaussian F

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem tandem_le (b : ∀ g, ‖f g‖ ≤ 1) (g : F) : ‖tandem f g‖ ≤ ‖g‖ := by
  rw [tandem,norm_tmul]
  exact mul_le_of_le_one_left (norm_nonneg _) (b g)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem tandem_cont (c : Continuous f) : Continuous (tandem f) := by
  unfold tandem
  fun_prop

theorem mixed_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    Integrable (fun g => dyad (tandem f g)) (stdGaussian F) := by
  refine (gaussPow 2).mono' (dyad_cont.comp (tandem_cont c)).aestronglyMeasurable
    (.of_forall fun g => ?_)
  rw [dyad_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (tandem_le b g) _

theorem mixed_symmetric (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) :
    (mat (mixed f)).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪mat (mixed f) x,y⟫ = ⟪x,mat (mixed f) y⟫
  rw [real_inner_comm _ x,mat_inner,mat_inner,mixed,inner_avg (mixed_int c b),
    inner_avg (mixed_int c b)]
  simp only [dyad,inner_tmul,mul_comm]

theorem mixed_test (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (M : F ⊗[ℝ] F) :
    ⟪mat (mixed f) M,M⟫ = probeSq f (mat M) := by
  rw [mat_inner,mixed,inner_avg (mixed_int c b)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  change ⟪dyad (tandem f g),dyad M⟫ = ⟪f g,mat M g⟫^2
  rw [dyad_inner,real_inner_comm M,tandem,← mat_inner,real_inner_comm]

theorem mixed_pos (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (M : F ⊗[ℝ] F) :
    0 ≤ ⟪mat (mixed f) M,M⟫ := by
  rw [mixed_test c b]
  exact integral_nonneg fun _ => sq_nonneg _

end Sketch
end BGT.Gap.Power.Rotations
