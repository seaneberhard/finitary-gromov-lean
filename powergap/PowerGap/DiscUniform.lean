/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscCorrection

/-! The exceptional-phase loss is bounded by the ratio of the two test lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

theorem Tiny.uniform [Nontrivial E] (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (r : L ∣ N) (p : 0 < L) (v : 1/2 ≤ ‖z‖^L) :
    ‖signal N V z‖ ≤ 44*(N:ℝ)/L := by
  have h : (L:ℝ)*(1/2)^2 ≤ ∑ i ∈ range L, (‖z‖^2)^i := by
    have w (i : ℕ) (hi : i ∈ range L) : (1/2:ℝ)^2 ≤ (‖z‖^2)^i := by
      rw [pow_right_comm]
      exact pow_le_pow_left₀ (by norm_num) (v.trans
        (pow_le_pow_of_le_one (norm_nonneg _) u (mem_range.mp hi).le)) 2
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum w
  rw [le_div_iff₀ (by positivity)]
  linarith only [(mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (t.all_rows u d l r)]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
