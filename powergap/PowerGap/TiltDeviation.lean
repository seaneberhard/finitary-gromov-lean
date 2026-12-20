/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SelectedMoment

/-! Control of the mean absolute deviation under a finite exponential tilt from a one-sided increase of the log partition function. -/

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

theorem positive_exp_le (x : ℝ) :
    exp ((1/2)*(|x|+x)) ≤ exp x+1 := by
  rcases le_total 0 x with u|u
  · rw [abs_of_nonneg u,show (1:ℝ)/2*(x+x) = x by ring]
    exact le_add_of_nonneg_right zero_le_one
  · rw [abs_of_nonpos u,neg_add_cancel,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem deviation_mean (ν : Law F) (h : ν.mean W = 0)
    (m : ν.mean (fun V => exp (W V)) = exp a) :
    ν.mean (fun V => |W V|) ≤ 2*(a+1) := by
  have y := (exp_mean ν W).trans_eq m
  rw [h,Real.exp_zero] at y
  have w := exp_mean ν (fun V => (1/2)*(|W V|+W V))
  have u := mean_mono ν fun V => positive_exp_le (W V)
  rw [ν.mean_add,m,ν.mean_const] at u
  rw [ν.factor,ν.mean_add,h,add_zero] at w
  have z : exp a+1 ≤ exp (a+1) := by
    rw [Real.exp_add]
    linarith only [y,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos a).le]
  linarith only [Real.exp_le_exp.mp (w.trans (u.trans z))]

theorem gibbs_deviation (ν : Law F) (W Z : Rot F → ℝ) (a : ℝ)
    (ha : (gibbs ν W).mean (fun V => Z V-W V) = a) :
    (gibbs ν W).mean (fun V => |Z V-W V-a|) ≤ 2*(logSum ν Z-logSum ν W-a+1) := by
  let μ := gibbs ν W
  apply deviation_mean (W := fun V => Z V-W V-a)
  · rw [mean_sub,ha,Law.mean_const,sub_self]
  · have y (V : Rot F) : exp (Z V-W V-a) = (exp a)⁻¹*exp (Z V-W V) := by
      rw [Real.exp_sub,div_eq_inv_mul]
    simp_rw [y]
    rw [Law.factor,gibbs_exp,Real.exp_sub _ a,div_eq_inv_mul]

theorem shift_weight (L : ℝ) (x g h : F) (M : F ⊗[ℝ] F) (s : ℝ) (V : Rot F) :
    utility L x (g+s • h) M V-utility L x g M V = L*s*⟪V x,h⟫ := by
  rw [utility,utility,inner_add_right,real_inner_smul_right]
  ring

theorem response_deviation (ν : Law F) (lp : 0 < L) (sp : 0 ≤ s) (M : F ⊗[ℝ] F)
    (x g h : F) :
    L*s*(posterior ν L x g M).mean (fun V => |⟪V x-response ν L x M g,h⟫|) ≤
      2*(L*potential ν L x M (g+s • h)-L*potential ν L x M g-
        L*s*⟪response ν L x M g,h⟫+1) := by
  have u := gibbs_deviation ν (utility L x g M) (utility L x (g+s • h) M)
    (L*s*⟪response ν L x M g,h⟫) (by
      simp_rw [shift_weight]
      rw [Law.factor,← Law.mean_inner]
      rfl)
  simp_rw [shift_weight,← mul_sub,← inner_sub_left,abs_mul (L*s),abs_of_nonneg (mul_nonneg lp.le sp)] at u
  rw [Law.factor] at u
  rw [potential,potential,mul_div_cancel₀ _ lp.ne',mul_div_cancel₀ _ lp.ne']
  exact u

end Sketch
end BGT.Gap.Power.Rotations
