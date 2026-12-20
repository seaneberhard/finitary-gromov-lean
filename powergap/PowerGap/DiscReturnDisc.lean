/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnShift

/-! The first-return series takes the truncated radial circle to the closed unit disk. -/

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

variable {V : Rot E}


def jump (N : ℕ) (V : Rot E) (z : ℂ) :=
  ∑ i ∈ range N, (visit V i:ℂ)*z^(i+1)

variable [Nontrivial E]
theorem jump_balance (V : Rot E) (N : ℕ) (z : ℂ) :
    waveEnergy V (N+1) z + ‖jump N V z‖^2 = 1 + ‖z‖^2*waveEnergy V N z := by
  have a := wave_balance V N (fun i => (z^i).re)
  have b := wave_balance V N (fun i => (z^i).im)
  rw [← wave_rotate,Complex.sq_norm,Complex.normSq_apply,← sq,← sq]
  simp only [waveEnergy,jump,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,pow_zero,Complex.one_re,Complex.one_im,
    one_pow] at a b ⊢
  linarith only [a,b]

theorem jump_unit (V : Rot E) (pos : 0 < N) (t : 3*‖z‖^N + ‖z‖^2 ≤ 1) :
    ‖jump N V z‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  linarith only [wave_drop V pos t,jump_balance V N z]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
