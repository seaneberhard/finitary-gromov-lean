/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianIncrease

/-! The expected length deficit of the tilted mean, including the cost of clipping a large Gaussian reward. Only first and fourth Gaussian moments are used. -/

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

theorem raw_deficit [Nontrivial F] (ν : Law F) (lp : 0 < L) (hx : ‖x‖ = 1)
    (M : F ⊗[ℝ] F) (sp : 0 ≤ s) :
    L*s*(1-meanSq (response ν L x M)) ≤ 32*(L*(s^2*dR F)+1) := by
  have c := potential_cont ν lp hx.le M
  have b := potential_move ν lp hx.le M
  have v := potential_integrable ν lp hx.le M
  have n := noise_increase b c v s
  have a := (add_int b c s).integral_prod_left
  have u := integrable_const (μ := stdGaussian F) (1:ℝ)
  have i := meanSq_int (response_cont ν lp.le hx.le M) fun g => response_le ν L M g hx.le
  have l := integral_mono ((int_sub u i).const_mul (L*s))
    ((int_add ((int_sub a v).const_mul L) u).const_mul 32) (first_deficit ν lp hx M sp)
  rw [integral_const_mul,integral_const_mul,integral_add ((int_sub a v).const_mul L) u,
    integral_sub u i,integral_const_mul,integral_sub a v,integral_const,probReal_univ,
    one_smul] at l
  exact l.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left n lp.le) le_rfl) (by norm_num))

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem clip_deficit (ν : Law F) (lp : 0 < L) (hx : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) (g : F) :
    ‖response ν L x M g‖^2 ≤ ‖fieldAt ν L x M g‖^2+‖g‖/L := by
  rcases le_total ‖g‖ L with h|h
  · simp only [fieldAt,Function.comp_apply,reward_eq lp h]
    exact le_add_of_nonneg_right (by positivity)
  · exact (pow_le_one₀ (norm_nonneg _) (response_le ν L M g hx)).trans
      (le_add_of_nonneg_of_le (sq_nonneg _) ((one_le_div lp).mpr h))

theorem clip_mean [Nontrivial F] (ν : Law F) (lp : 0 < L) (hx : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    meanSq (response ν L x M) ≤ meanSq (fieldAt ν L x M)+dR F/L := by
  have a := meanSq_int (response_cont ν lp.le hx M) fun g => response_le ν L M g hx
  have b := meanSq_int (field_fit ν lp hx M).1
    (fun g => response_le ν L M (reward L g) hx)
  have n := (gaussNorm (F := F)).div_const L
  refine (integral_mono a (int_add b n) (clip_deficit ν lp hx M)).trans ?_
  rw [integral_add b n,integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right gaussNorm_le lp.le)

end Sketch
end BGT.Gap.Power.Rotations
