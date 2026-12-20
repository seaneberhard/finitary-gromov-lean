/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewEstimate
public import PowerGap.RadiusVariation

/-! Linear probes of a Gaussian field. The transverse component is tested against the identity and a skew probe before discarding its exceptional directions. -/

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
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

def probeSq (f : F → F) (X : F →L[ℝ] F) := ∫ g, ⟪f g,X g⟫^2 ∂stdGaussian F

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem probe_point (X : F →L[ℝ] F) (g : F) (p : ‖y‖ ≤ 1) :
    ⟪y,X g⟫^2 ≤ ‖X‖^2*‖g‖^2 := by
  rw [← sq_abs,← mul_pow,real_inner_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) ((inner_estimate _ p).trans (X.le_opNorm _)) _

theorem probe_int (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (X : F →L[ℝ] F) :
    Integrable (fun g => ⟪f g,X g⟫^2) (stdGaussian F) := by
  refine ((gaussPow 2).const_mul (‖X‖^2)).mono' (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact probe_point _ _ (b _)

omit [BorelSpace F] in
theorem probe_smul (f : F → F) (X : F →L[ℝ] F) (r : ℝ) :
    probeSq f (r • X) = r^2 * probeSq f X := by
  simp only [probeSq,smul_apply,real_inner_smul_right,mul_pow,integral_const_mul]

theorem probe_le (b : ∀ g, ‖f g‖ ≤ 1) (X : F →L[ℝ] F) :
    probeSq f X ≤ ‖X‖^2*dR F := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((gaussPow 2).const_mul (‖X‖^2)) (.of_forall fun g => probe_point X _ (b g))).trans ?_
  rw [integral_const_mul,gaussNormSq]

theorem probe_add (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1) (X Y : F →L[ℝ] F) :
    probeSq f (X+Y) ≤ 2*(probeSq f X+probeSq f Y) := by
  have a := probe_int c b X
  have y := probe_int c b Y
  refine (integral_mono (probe_int c b _) ((int_add a y).const_mul 2) fun g => ?_).trans ?_
  · simp only [add_apply,inner_add_right]
    linarith only [sq_nonneg (⟪f g,X g⟫-⟪f g,Y g⟫)]
  · rw [integral_const_mul,integral_add a y]
    exact le_rfl

theorem transverse_probe_id [Nontrivial F] (ν : Law F) (L : ℝ) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    probeSq (transverse ν L x M) 1 ≤ 2 := by
  have d : 0 < dR F := dR_pos
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((gauss_radius_var_int (F := F)).div_const (dR F)) (.of_forall fun g => ?_)).trans ?_
  · change ⟪transverse ν L x M g,g⟫^2 ≤ (‖g‖^2-dR F)^2/dR F
    have e := pow_le_pow_left₀ (by positivity) (away_inner (Real.sqrt_pos.mpr d)
      (response_le ν L M (reward L g) p) g) 2
    rw [mul_pow,Real.sq_sqrt d.le,sq_abs,sq_abs,mul_comm] at e
    exact (le_div_iff₀ d).mpr e
  · rw [integral_div,gauss_radius_var,mul_div_cancel_right₀ _ d.ne']

omit [MeasurableSpace F] [BorelSpace F] in
theorem away_skew (sk : adjoint X = -X) (g y : F) :
    ⟪offAxis g y,X g⟫ = ⟪y,X g⟫ := by
  rw [offAxis,away,inner_sub_left,real_inner_smul_left,radial,real_inner_smul_left,
    skew_inner_zero sk]
  ring

omit [BorelSpace F] in
theorem transverse_probe_skew (ν : Law F) (L : ℝ) (x : F) (M : F ⊗[ℝ] F)
    (sk : adjoint X = -X) :
    probeSq (transverse ν L x M) X = probeSq (fieldAt ν L x M) X := by
  simp only [probeSq,transverse,away_skew sk]

end Sketch
end BGT.Gap.Power.Rotations
