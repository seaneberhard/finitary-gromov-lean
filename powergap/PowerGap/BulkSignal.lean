/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkStrong

/-! The real trace polynomial in unnormalised units. -/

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

theorem real_signal [Nontrivial E] (V : Rot E) (z : ℂ) (m : ℕ) :
    dR E * (signal m V z).re =
      ∑ j ∈ range m, realTr (op (V^(j+1))) * (z^(j+1)).re := by
  unfold signal realPoly poly
  rw [mul_sum,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [show z*((↑(coeff V i):ℂ)*z^i) = (↑(coeff V i):ℂ)*z^(i+1) by ring,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,coeff,tau_eq]
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (dR_pos (E := E)).ne',one_mul]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
