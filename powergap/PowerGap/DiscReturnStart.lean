/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscSignal
public import PowerGap.NormalizedFrame

/-! First returns of the normalized identity to its own span. -/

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


def away (V : Rot E) : ℕ → E →L[ℝ] E
  | 0 => 1
  | n+1 => op V*away V n - tau (op V*away V n) • (1 : E →L[ℝ] E)

def visit (V : Rot E) (n : ℕ) := tau (op V*away V n)

variable [Nontrivial E]

theorem away_trace (V : Rot E) (n : ℕ) : tau (away V (n+1)) = 0 := by
  rw [away,map_sub,map_smul,tau_one,smul_eq_mul,mul_one,sub_self]

theorem split_frame (C : E →L[ℝ] E) :
    ‖frame (C - tau C • (1 : E →L[ℝ] E))‖^2 + (tau C)^2 = ‖frame C‖^2 := by
  have a : frame (tau C • (1 : E →L[ℝ] E)) = tau C • frame (1 : E →L[ℝ] E) := by
    rw [frame,vec_smul,smul_comm,← frame]
  rw [frame_sub,a,norm_sub_sq_real]
  erw [real_inner_smul_right (frame C) (frame (1:E →L[ℝ] E)),real_inner_comm,frame_inner,
    adjoint_one,one_mul]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,frame_square (1 : E →L[ℝ] E),adjoint_one,one_mul,tau_one]
  ring

theorem away_square (V : Rot E) (n : ℕ) :
    ‖frame (away V (n+1))‖^2 + (visit V n)^2 = ‖frame (away V n)‖^2 := by
  rw [away,visit,split_frame,frame_left]

theorem away_norm (V : Rot E) (n : ℕ) : ‖frame (away V n)‖ ≤ 1 := by
  induction n with
  | zero =>
    simpa only [away,map_one] using (frame_unit (1 : Rot E)).le
  | succ n ih =>
    have a := pow_le_pow_left₀ (norm_nonneg _) ih 2
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
      ((away_square V n).le.trans a)) zero_le_one

theorem visit_bound (V : Rot E) (n : ℕ) : |visit V n| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((away_square V n).le.trans
    (pow_le_pow_left₀ (norm_nonneg _) (away_norm V n) _))
end Disc

end Sketch
end BGT.Gap.Power.Rotations
