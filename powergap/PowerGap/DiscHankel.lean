/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscDyadic

/-! First moment of the radial Fourier sums of an arbitrary contraction coefficient. -/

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


def firstRate (h N : ℕ) : ℝ := 4*((h:ℝ)+1)^3*N

theorem coeff_rate (l : N ≤ 2^h)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖realPoly N (powerCoeff T x y) (z₀ k)‖ ≤ firstRate h N := by
  by_cases p : N = 0
  · simp [p,firstRate]
  obtain ⟨D,U⟩ := sweep_both le_rfl l l q r s w
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  rw [mul_sum]
  have A (k : ℕ) : (N:ℝ)*‖realPoly N (powerCoeff T x y) (z₀ k)‖ ≤
      ‖down N (powerCoeff T x y) (z₀ k)‖ + ‖up N (powerCoeff T x y) (z₀ k)‖ := by
    refine le_trans ?_ (norm_add_le _ _)
    rw [up,add_sub_cancel,norm_mul,Complex.norm_natCast]
  refine (sum_le_sum fun k _ => A k).trans ?_
  rw [sum_add_distrib]
  unfold firstRate
  linarith only [D,U,show 0 ≤ ((h:ℝ)+1)^2*(N:ℝ)^2 by positivity]

omit [FiniteDimensional ℝ E] in
theorem bilinear_norm (e : 0 ≤ ε)
    (q : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ⟪x,M y⟫ ≤ ε) : ‖M‖ ≤ ε := by
  refine opNorm_le_of_unit_norm e (fun y hy => ?_)
  by_cases a : ‖M y‖ = 0
  · exact a.le.trans e
  have r : ‖‖M y‖⁻¹ • M y‖ ≤ 1 := by simp [norm_smul,inv_mul_cancel₀ a]
  have h := q _ _ r hy.le
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
    inv_mul_cancel₀ a,one_mul] at h
end Disc

end Sketch
end BGT.Gap.Power.Rotations
