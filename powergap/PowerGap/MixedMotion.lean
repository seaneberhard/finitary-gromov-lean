/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedForm

/-! The mixed covariance intertwines the induced action on matrices. The loss in the commutator estimate is only linear in the dimension. -/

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

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem dyad_sub_bound (p : ‖x‖ ≤ r) (q : ‖y‖ ≤ r) : ‖dyad x-dyad y‖ ≤ 2*r*‖x-y‖ := by
  have h : dyad x-dyad y = (x-y) ⊗ₜ[ℝ] x+y ⊗ₜ[ℝ] (x-y) := by
    rw [dyad,dyad,sub_tmul,tmul_sub]
    abel
  rw [h,two_mul,add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_tmul,norm_tmul,mul_comm ‖x-y‖]
  exact add_le_add (mul_le_mul_of_nonneg_right p (norm_nonneg _))
    (mul_le_mul_of_nonneg_right q (norm_nonneg _))

omit [MeasurableSpace F] [BorelSpace F] in
theorem tandem_rot (b : ∀ g, ‖f g‖ ≤ 1)
    (v : ∀ g, ‖V (f g)-f (V g)‖ ≤ δ) (g : F) :
    ‖adRot (adRot V) (dyad (tandem f g))-dyad (tandem f (V g))‖ ≤ (2*δ)*‖g‖^2 := by
  rw [← dyad_rot]
  refine (dyad_sub_bound (((adRot V).norm_map _).le.trans (tandem_le b g))
    ((tandem_le b _).trans_eq (V.norm_map _))).trans ?_
  change 2*‖g‖*‖congrIsometry V V (f g ⊗ₜ[ℝ] g)-f (V g) ⊗ₜ[ℝ] V g‖ ≤ _
  rw [congrIsometry_apply,congr_tmul]
  change 2*‖g‖*‖V (f g) ⊗ₜ[ℝ] V g-f (V g) ⊗ₜ[ℝ] V g‖ ≤ _
  rw [← sub_tmul,norm_tmul,V.norm_map]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (v g) (norm_nonneg _))
    (by positivity : 0 ≤ 2*‖g‖)).trans_eq ?_
  ring

theorem mixed_move (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (v : ∀ g, ‖V (f g)-f (V g)‖ ≤ δ) :
    ‖adRot (adRot V) (mixed f)-mixed f‖ ≤ 2*δ*dR F := by
  let J := fun g => dyad (tandem f g)
  let A := adRot (adRot V)
  have p : Integrable J (stdGaussian F) := mixed_int c b
  have a : Integrable (fun g => A (J g)) (stdGaussian F) := (op A).integrable_comp p
  have d : Integrable (fun g => J (V g)) (stdGaussian F) :=
    ((rotate_gaussian V).integrable_comp p.aestronglyMeasurable).mpr p
  have s : (∫ g, A (J g) ∂stdGaussian F) = A (∫ g, J g ∂stdGaussian F) :=
    A.toLinearIsometry.integral_comp_comm _
  change ‖A (∫ g, J g ∂stdGaussian F)-(∫ g, J g ∂stdGaussian F)‖ ≤ _
  rw [← s,← rotate_average V J,← integral_sub a d]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (int_sub a d).norm
    ((gaussPow 2).const_mul (2*δ)) (tandem_rot b v)).trans_eq ?_)
  rw [integral_const_mul,gaussNormSq]

theorem mixed_fixed (c : Continuous f) (b : ∀ g, ‖f g‖ ≤ 1)
    (v : ∀ g, ‖V (f g)-f (V g)‖ ≤ δ) :
    commError (mat (mixed f)) (adRot V) ≤ 2*δ*dR F := by
  have m : mat (adRot (adRot V) (mixed f)) =
      op (adRot V)*mat (mixed f)*op (adRot V)⁻¹ := mat_act (adRot V) _
  rw [commError_as_conjugate,norm_sub_rev,← m,← map_sub]
  exact (mat_op _).trans (mixed_move c b v)

end Sketch
end BGT.Gap.Power.Rotations
