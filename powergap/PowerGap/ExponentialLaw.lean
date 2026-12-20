/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LossTarget

/-! Finite exponential reweighting of rotation laws. The support is unchanged, and the log normalizer is a scalar potential for every tilted mean. -/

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

theorem atom_positive (ν : Law F) : ∃ i ∈ ν.atoms, 0 < ν.mass i := by
  obtain ⟨i,m,e⟩ := exists_ne_zero_of_sum_ne_zero (ν.total.trans_ne one_ne_zero)
  exact ⟨i,m,lt_of_le_of_ne (ν.pos _ m) (Ne.symm e)⟩

theorem positive_mean (ν : Law F) (pos : ∀ V, 0 < W V) : 0 < ν.mean W := by
  obtain ⟨i,h,m⟩ := atom_positive ν
  exact sum_pos' (fun j b => mul_nonneg (ν.pos j b) (pos _).le)
    ⟨i,h,mul_pos m (pos i.2)⟩

def logSum (ν : Law F) (W : Rot F → ℝ) := log (ν.mean (fun U => exp (W U)))

theorem exp_logSum (ν : Law F) (W : Rot F → ℝ) :
    exp (logSum ν W) = ν.mean (fun U => exp (W U)) :=
  Real.exp_log (positive_mean ν (fun U => exp_pos (W U)))

def gibbs (ν : Law F) (W : Rot F → ℝ) : Law F where
  atoms := ν.atoms
  mass := fun i => ν.mass i * exp (W i.2-logSum ν W)
  pos := fun i hi => mul_nonneg (ν.pos i hi) (exp_pos _).le
  total := by
    simp_rw [Real.exp_sub,← mul_div_assoc]
    rw [← sum_div,exp_logSum]
    exact div_self (positive_mean ν (fun U => exp_pos (W U))).ne'

theorem gibbs_mean (ν : Law F) (W : Rot F → ℝ) (p : Rot F → E) :
    (gibbs ν W).mean p = ν.tilt (fun U => exp (W U)) p := by
  unfold Law.tilt Law.mean
  rw [smul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [gibbs,smul_smul,Real.exp_sub,exp_logSum]
  congr 1
  simp only [Law.mean,smul_eq_mul,div_eq_mul_inv]
  ring

theorem gibbs_exp (ν : Law F) (W Z : Rot F → ℝ) :
    (gibbs ν W).mean (fun U => exp (Z U-W U)) = exp (logSum ν Z-logSum ν W) := by
  rw [Real.exp_sub,exp_logSum ν Z]
  unfold Law.mean
  rw [sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  change ν.mass i * exp (W i.2-logSum ν W) * exp (Z i.2-W i.2) = ν.mass i * exp _ / _
  rw [mul_assoc,← Real.exp_add,show W i.2-logSum ν W + (Z i.2-W i.2) =
    Z i.2-logSum ν W by ring,Real.exp_sub,← mul_div_assoc]

theorem gibbs_zero (ν : Law F) : gibbs ν (fun _ => 0) = ν := by
  have e : logSum ν (fun _ => 0) = 0 := by rw [logSum,Real.exp_zero,ν.mean_const,Real.log_one]
  cases ν
  simp only [gibbs,e,sub_zero,Real.exp_zero,mul_one]

end Sketch
end BGT.Gap.Power.Rotations
