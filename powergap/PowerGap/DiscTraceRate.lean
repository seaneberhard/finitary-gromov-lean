/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscDual

/-! The radial first moment for any trace-class error tested against powers of a contraction. -/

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


omit [FiniteDimensional ℝ E] in
theorem thin_dual (p : Thin A ε) (v : 0 < η) (m : ‖M‖ ≤ η) :
    tau (M*A) ≤ η*ε := by
  have r : ‖η⁻¹ • M‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ v,mul_one]
    exact m
  have a := (le_abs_self _).trans (p _ r)
  rwa [smul_mul_assoc,map_smul,smul_eq_mul,inv_mul_le_iff₀ v] at a

def traceSeq (T A : E →L[ℝ] E) (i : ℕ) := tau (T^i*A)

theorem trace_rate (l : N ≤ 2^h) (q : ‖T‖ ≤ 1) (p : Thin A ε)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    ∑ k ∈ range N, ‖realPoly N (traceSeq T A) (z₀ k)‖ ≤ firstRate h N * ε := by
  by_cases n : N = 0
  · simp [n,firstRate]
  choose u s r using fun k => unit_choice (realPoly N (traceSeq T A) (z₀ k))
  refine le_trans ?_ (thin_dual p (by unfold firstRate; positivity) (dual_norm l q s w))
  refine le_of_eq ?_
  simp_rw [← r]
  rw [dual_eq]
  simp only [dualOp,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,traceSeq]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
