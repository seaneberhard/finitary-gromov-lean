/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscHankel

/-! Real operator duality for a sum of complex polynomials. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


variable {u : ℕ → ℂ}

theorem unit_choice (z : ℂ) : ∃ t : ℂ, ‖t‖ ≤ 1 ∧ (t*z).re = ‖z‖ := by
  by_cases p : z = 0
  · exact ⟨0,by simp,by simp [p]⟩
  have b := norm_ne_zero_iff.mpr p
  refine ⟨conj z / ‖z‖,?_,?_⟩
  · simp [div_self b]
  rw [div_mul_eq_mul_div,mul_comm (conj z),multiply_conj,← Complex.ofReal_div,
    Complex.ofReal_re,sq,mul_div_cancel_right₀ _ b]

def dualOp (T : E →L[ℝ] E) (N : ℕ) (u z₀ : ℕ → ℂ) :=
  ∑ k ∈ range N, ∑ i ∈ range N, (u k * (z₀ k)^i).re • T^i

theorem dual_eq (f : ℕ → ℝ) (N : ℕ) (u z₀ : ℕ → ℂ) :
    ∑ k ∈ range N, (u k * realPoly N f (z₀ k)).re =
      ∑ k ∈ range N, ∑ i ∈ range N, (u k * (z₀ k)^i).re * f i := by
  simp only [realPoly,poly,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm (↑(f i):ℂ),← mul_assoc,Complex.mul_re]
  simp

theorem dual_norm (l : N ≤ 2^h) (q : ‖T‖ ≤ 1) (s : ∀ k, ‖u k‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ‖dualOp T N u z₀‖ ≤ firstRate h N := by
  refine bilinear_norm (by unfold firstRate; positivity) ?_
  intro x y a b
  refine le_trans ?_ (coeff_rate l q a b w)
  have d : ⟪x,dualOp T N u z₀ y⟫ =
      ∑ k ∈ range N, (u k * realPoly N (powerCoeff T x y) (z₀ k)).re := by
    rw [dual_eq]
    simp only [dualOp,sum_apply,smul_apply,
      inner_sum,real_inner_smul_right,powerCoeff]
  rw [d]
  refine sum_le_sum fun k _ => (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (s k)
end Disc

end Sketch
end BGT.Gap.Power.Rotations
