/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LogPotential

/-! A global Lipschitz estimate for arbitrary bounded vector observables under changes of the log weights. No positive lower bound on individual masses is needed. -/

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

theorem exp_sub_upper (a b : ℝ) : exp a-exp b ≤ exp a*|a-b| := by
  have x := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,add_sub_cancel] at x
  linarith only [x,mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (Real.exp_pos a).le]

theorem exp_change (le : |a-b| ≤ δ) : |exp a-exp b| ≤ (exp a+exp b)*δ := by
  have l : 0 ≤ δ := (abs_nonneg _).trans le
  have p := (exp_sub_upper a b).trans (mul_le_mul_of_nonneg_left le (Real.exp_pos a).le)
  have q := exp_sub_upper b a
  rw [abs_sub_comm b] at q
  replace q := q.trans (mul_le_mul_of_nonneg_left le (Real.exp_pos b).le)
  exact abs_le.mpr ⟨by linarith only [q,mul_nonneg (exp_pos a).le l],
    by linarith only [p,mul_nonneg (exp_pos b).le l]⟩

theorem gibbs_mass (ν : Law F) (le : ∀ V, |Z V-W V| ≤ δ) (i : Mark F) (h : i ∈ ν.atoms) :
    |(gibbs ν Z).mass i-(gibbs ν W).mass i| ≤
      ((gibbs ν Z).mass i+(gibbs ν W).mass i)*(2*δ) := by
  have l : |(Z i.2-logSum ν Z)-(W i.2-logSum ν W)| ≤ 2*δ := by
    rw [show (Z i.2-logSum ν Z)-(W i.2-logSum ν W) =
      (Z i.2-W i.2)-(logSum ν Z-logSum ν W) by ring,two_mul]
    exact (abs_sub _ _).trans (add_le_add (le _) (logSum_move ν le))
  simp only [gibbs,← mul_sub,abs_mul,abs_of_nonneg (ν.pos i h),← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_change l) (ν.pos i h)

theorem gibbs_lipschitz (ν : Law F) (le : ∀ V, |Z V-W V| ≤ δ)
    {p : Rot F → E} (small : ∀ V, ‖p V‖ ≤ 1) :
    ‖(gibbs ν Z).mean p-(gibbs ν W).mean p‖ ≤ 4*δ := by
  let μ := gibbs ν Z
  let ξ := gibbs ν W
  change ‖∑ i ∈ ν.atoms, μ.mass i • p i.2 - ∑ i ∈ ν.atoms, ξ.mass i • p i.2‖ ≤ _
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have q : ∑ i ∈ ν.atoms, (μ.mass i+ξ.mass i)*(2*δ) = 4*δ := by
    rw [← sum_mul,sum_add_distrib,show ∑ i ∈ ν.atoms, μ.mass i = 1 from μ.total,
      show ∑ i ∈ ν.atoms, ξ.mass i = 1 from ξ.total]
    ring
  refine le_trans ?_ q.le
  apply sum_le_sum
  intro i hi
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (small _)).trans (gibbs_mass ν le _ hi)

end Sketch
end BGT.Gap.Power.Rotations
