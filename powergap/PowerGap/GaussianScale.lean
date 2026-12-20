/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanPenalty

/-! First and second Euclidean moments with the exact normalization of the standard Gaussian used throughout. -/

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

theorem gaussLp (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (m : ℕ) :
    MemLp id (m : ENNReal) (stdGaussian F) :=
  IsGaussian.memLp_id _ _ (by simp)

theorem gaussPow (m : ℕ) : Integrable (fun g : F => ‖g‖^m) (stdGaussian F) := by
  by_cases e : m = 0
  · simp [e]
  exact (gaussLp F m).integrable_norm_pow e

theorem gaussNorm : Integrable (fun g : F => ‖g‖) (stdGaussian F) := by
  simpa using (gaussPow (F := F) 1)

theorem gauss_pair (x y : F) :
    (∫ g, ⟪x,g⟫*⟪y,g⟫ ∂stdGaussian F) = ⟪x,y⟫ := by
  have e := covarianceBilin_apply (IsGaussian.memLp_id (stdGaussian F) 2 (by simp)) x y
  simp only [covarianceBilin_stdGaussian,id_eq,integral_id_stdGaussian,sub_zero] at e
  exact e.symm.trans (innerSL_apply_apply ℝ x y)

theorem gauss_sq (x : F) :
    (∫ g, ⟪x,g⟫^2 ∂stdGaussian F) = ‖x‖^2 := by
  simp_rw [sq]
  rw [gauss_pair,real_inner_self_eq_norm_sq,sq]

theorem gauss_coord_int (x : F) : Integrable (fun g => ⟪x,g⟫^2) (stdGaussian F) := by
  refine ((gaussPow (F := F) 2).const_mul (‖x‖^2)).mono'
    (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) x g) 2

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem parseval_real (x : F) : ∑ i, ⟪e i,x⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact (sum_congr rfl fun i _ => by rw [sq,real_inner_comm (e i) x]).trans
    (e.sum_inner_mul_inner x x)

theorem gaussNormSq :
    (∫ g : F, ‖g‖^2 ∂stdGaussian F) = dR F := by
  let e := stdOrthonormalBasis ℝ F
  simp_rw [← parseval_real e]
  rw [integral_finsetSum univ (fun i _ => gauss_coord_int (e i))]
  simp [gauss_sq,e.orthonormal.norm_eq_one,dR]

theorem gaussNorm_le [Nontrivial F] :
    (∫ g : F, ‖g‖ ∂stdGaussian F) ≤ dR F := by
  have h := integral_mono (gaussNorm (F := F))
    (((gaussPow (F := F) 2).add (integrable_const (1:ℝ))).div_const 2)
    (show ∀ g : F, ‖g‖ ≤ (‖g‖^2+1)/2 from fun g => by nlinarith [sq_nonneg (‖g‖-1)])
  simp only [Pi.add_apply] at h
  rw [integral_div,integral_add (gaussPow _) (integrable_const _),gaussNormSq,integral_const,
    probReal_univ,one_smul] at h
  have p : 1 ≤ dR F := by unfold dR; exact_mod_cast (finrank_pos (R := ℝ) (M := F))
  linarith only [h,p]

end Sketch
end BGT.Gap.Power.Rotations
