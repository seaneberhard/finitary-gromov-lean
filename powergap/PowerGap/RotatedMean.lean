/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TiltRotation

/-! Rotation invariance of the Gaussian turns the pointwise moment estimate into a uniform bound for the conjugated penalty. -/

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

variable [DecidableEq (Rot F)]

variable [FiniteDimensional ℝ F]

variable [MeasurableSpace F] [BorelSpace F] {I : Type} [Fintype I] [Nonempty I]
  {e : OrthonormalBasis I ℝ F}

omit [DecidableEq (Rot F)] in
theorem rotate_gaussian (V : Rot F) : MeasurePreserving V (stdGaussian F) (stdGaussian F) :=
  ⟨V.continuous.measurable,stdGaussian_map V⟩

omit [DecidableEq (Rot F)] in
theorem rotate_average (V : Rot F) (f : F → E) :
    (∫ g, f (V g) ∂stdGaussian F) = ∫ g, f g ∂stdGaussian F :=
  (rotate_gaussian V).integral_comp V.toMeasurableEquiv.measurableEmbedding f

omit [DecidableEq (Rot F)] in
theorem average_motion [CompleteSpace E] (V : Rot F) (A : Rot E) {f h : F → E}
    (p : Integrable f (stdGaussian F)) (q : Integrable h (stdGaussian F))
    (le : ∀ g, ‖A (f g)-h (V g)‖ ≤ δ) :
    ‖A (∫ g, f g ∂stdGaussian F) - ∫ g, h g ∂stdGaussian F‖ ≤ δ := by
  have a : Integrable (fun g => A (f g)) (stdGaussian F) :=
    (op A).integrable_comp p
  have b := ((rotate_gaussian V).integrable_comp q.aestronglyMeasurable).mpr q
  have z := integral_difference a b le
  have s : (∫ g, A (f g) ∂stdGaussian F) = A (∫ g, f g ∂stdGaussian F) :=
    A.toLinearIsometry.integral_comp_comm _
  rw [← s,← rotate_average V h]
  exact z

theorem WeakLaw.interim_shift (a : WeakLaw big k P ν) (p : ‖x‖ ≤ 1) (b : ‖M‖ ≤ temp t)
    (v : V ∈ P) :
    ‖adRot V (interim ν (temp t) x M)-interim ν (temp t) x (adRot V M)‖ ≤
      68*slack big k 100 :=
  average_motion V (adRot V) (matrix_int ν (temp_pos big) p M)
    (matrix_int ν (temp_pos big) p _) (fun g => a.matrix_shift p b g v)

theorem WeakLaw.mixture_shift (a : WeakLaw big k P ν) (e : OrthonormalBasis I ℝ F)
    (b : ‖M‖ ≤ temp t) (v : V ∈ P) :
    ‖adRot V (mixture e ν (temp t) M)-mixture e ν (temp t) (adRot V M)‖ ≤
      68*slack big k 100 := by
  rw [mixture,mixture,vAvg_map,vAvg_sub]
  exact vAvg_le (fun i => a.interim_shift (e.orthonormal.norm_eq_one i).le b v)

theorem WeakLaw.penalty_shift (a : WeakLaw big k P ν)
    (fix : correction e ν (temp t) M = M) (v : V ∈ P) :
    ‖M-adRot V M‖ ≤ temp t * (68*slack big k 100) := by
  have lp := temp_pos big
  refine (penalty_move e lp fix _).trans ?_
  have b := a.mixture_shift e (penalty_norm e lp fix) v
  rw [norm_sub_rev]
  have u : adRot V M = temp t • adRot V (mixture e ν (temp t) M) := by
    calc
      _ = adRot V (correction e ν (temp t) M) := congrArg _ fix.symm
      _ = _ := by rw [correction,map_smul]
  conv_lhs => arg 1; lhs; rw [u]
  rw [correction,← smul_sub,norm_smul,Real.norm_of_nonneg lp.le]
  exact mul_le_mul_of_nonneg_left b lp.le

end Sketch
end BGT.Gap.Power.Rotations
