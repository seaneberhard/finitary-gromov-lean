/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FirstAbsolute
public import PowerGap.TiltDeviation

/-! Gaussian integration of the absolute deviation. The inner integral is a finite weighted average, with no differentiation or regularization. -/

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

def spreadAt (ν : Law F) (x h : F) :=
  ν.mean fun V => |⟪V x-bary ν x,h⟫|

theorem spreadAt_int (ν : Law F) (x : F) :
    Integrable (spreadAt ν x) (stdGaussian F) := by
  unfold spreadAt Law.mean
  exact integrable_finsetSum _ (fun i _ => (gauss_abs_int _).const_mul (ν.mass i))

theorem spreadAt_avg (ν : Law F) (hx : ‖x‖ = 1) :
    1-‖bary ν x‖^2 ≤ 16*∫ h, spreadAt ν x h ∂stdGaussian F := by
  have u : (∫ h, spreadAt ν x h ∂stdGaussian F) =
      ν.mean fun V => ∫ h, |⟪V x-bary ν x,h⟫| ∂stdGaussian F := by
    simp only [spreadAt,Law.mean,smul_eq_mul]
    rw [integral_finsetSum _ (fun i _ => (gauss_abs_int _).const_mul (ν.mass i))]
    simp only [integral_const_mul]
  rw [u,← ν.factor]
  have q (V : Rot F) : ‖V x-bary ν x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [V.norm_map,hx]; linarith only [bary_le ν hx.le])
  refine le_trans ?_ (mean_mono ν fun V => gauss_abs (q V))
  rw [bary_change,real_inner_self_eq_norm_sq,hx]
  linarith

theorem one_shift_int (ν : Law F) (lp : 0 < L) (hx : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F)
    (s : ℝ) (g : F) :
    Integrable (fun h => potential ν L x M (g+s • h)) (stdGaussian F) := by
  have d := potential_cont ν lp hx M
  refine ((gaussNorm.const_mul |s|).add (integrable_const |potential ν L x M g|)).mono'
    (by fun_prop) (.of_forall fun h => ?_)
  have w := potential_move ν lp hx M (g+s • h) g
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at w
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans w)

theorem first_deficit (ν : Law F) (lp : 0 < L) (hx : ‖x‖ = 1) (M : F ⊗[ℝ] F)
    (sp : 0 ≤ s) (g : F) :
    L*s*(1-‖response ν L x M g‖^2) ≤
      32*(L*((∫ h, potential ν L x M (g+s • h) ∂stdGaussian F)-potential ν L x M g)+1) := by
  let m := posterior ν L x g M
  have a := (one_shift_int ν lp hx.le M s g).const_mul L
  have b := integrable_const (μ := stdGaussian F) (L*potential ν L x M g)
  have c := (gauss_linear_int (response ν L x M g)).const_mul (L*s)
  have d := integrable_const (μ := stdGaussian F) (1:ℝ)
  have u := integral_mono ((spreadAt_int m x).const_mul (L*s))
    ((int_add (int_sub (int_sub a b) c) d).const_mul 2)
    (response_deviation ν lp sp M x g)
  rw [integral_const_mul,integral_const_mul,integral_add (int_sub (int_sub a b) c) d,
    integral_sub (int_sub a b) c,integral_sub a b,integral_const_mul,integral_const_mul,
    integral_const_mul,gauss_linear,integral_const,integral_const,probReal_univ,one_smul,one_smul] at u
  have e : 1-‖response ν L x M g‖^2 ≤ 16*∫ h, spreadAt m x h ∂stdGaussian F :=
    spreadAt_avg m hx
  linarith only [u,mul_le_mul_of_nonneg_left e (mul_nonneg lp.le sp)]

end Sketch
end BGT.Gap.Power.Rotations
