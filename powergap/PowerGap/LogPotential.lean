/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ExponentialLaw

/-! Convex tangent and monotonicity inequalities for the finite tilt, without differentiating an integral. -/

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

theorem mean_mono (ν : Law F) (le : ∀ V, W V ≤ Z V) : ν.mean W ≤ ν.mean Z :=
  sum_le_sum fun _ h => mul_le_mul_of_nonneg_left (le _) (ν.pos _ h)

theorem mean_sub (ν : Law F) (W Z : Rot F → ℝ) :
    ν.mean (fun V => W V-Z V) = ν.mean W-ν.mean Z := by
  simp only [Law.mean,smul_sub,sum_sub_distrib]

theorem mean_neg (ν : Law F) (W : Rot F → ℝ) :
    ν.mean (fun V => -W V) = -ν.mean W := by
  simp only [Law.mean,smul_neg,sum_neg_distrib]

theorem exp_mean (ν : Law F) (W : Rot F → ℝ) :
    exp (ν.mean W) ≤ ν.mean (fun V => exp (W V)) := by
  have h := mean_mono ν (fun V => Real.add_one_le_exp (W V-ν.mean W))
  rw [ν.mean_add,mean_sub,ν.mean_const,ν.mean_const,sub_self,zero_add] at h
  have e : (fun V => exp (W V-ν.mean W)) =
      (fun V => (exp (ν.mean W))⁻¹*exp (W V)) := by
    funext V
    rw [Real.exp_sub,div_eq_inv_mul]
  rw [e,ν.factor,le_inv_mul_iff₀ (Real.exp_pos _),mul_one] at h
  exact h

theorem logSum_base (ν : Law F) (W : Rot F → ℝ) : ν.mean W ≤ logSum ν W := by
  rw [← Real.exp_le_exp,exp_logSum]
  exact exp_mean _ _

theorem logSum_tangent (ν : Law F) (W Z : Rot F → ℝ) :
    (gibbs ν W).mean (fun V => Z V-W V) ≤ logSum ν Z-logSum ν W := by
  rw [← Real.exp_le_exp,← gibbs_exp]
  exact exp_mean _ _

theorem tilt_mono (ν : Law F) (W Z : Rot F → ℝ) :
    (gibbs ν W).mean (fun V => Z V-W V) ≤ (gibbs ν Z).mean (fun V => Z V-W V) := by
  refine (logSum_tangent ν W Z).trans ?_
  have h := logSum_tangent ν Z W
  rw [mean_sub] at h ⊢
  linarith only [h]

theorem tilt_gain (ν : Law F) (W : Rot F → ℝ) : ν.mean W ≤ (gibbs ν W).mean W := by
  simpa only [gibbs_zero,sub_zero] using tilt_mono ν (fun _ => 0) W

theorem logSum_move (ν : Law F) (le : ∀ V, |Z V-W V| ≤ δ) :
    |logSum ν Z-logSum ν W| ≤ δ := by
  have h := logSum_tangent ν W Z
  have e := logSum_tangent ν Z W
  have a := (gibbs ν W).le_mean (f := fun V => Z V-W V)
    (fun V => (abs_le.mp (le V)).1)
  have b := (gibbs ν Z).le_mean (f := fun V => W V-Z V)
    (c := -δ) (fun V => by linarith only [(abs_le.mp (le V)).2])
  exact abs_le.mpr ⟨a.trans h,by linarith only [b,e]⟩

end Sketch
end BGT.Gap.Power.Rotations
