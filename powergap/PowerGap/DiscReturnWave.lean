/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnStart

/-! An exact identity for shifted real coefficient lists. -/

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


def wave (V : Rot E) (N : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range N, f i • away V i

omit [FiniteDimensional ℝ E] in
theorem wave_next (V : Rot E) (N : ℕ) (f : ℕ → ℝ) :
    wave V (N+1) f - f 0 • (1 : E →L[ℝ] E) =
      op V * wave V N (fun i => f (i+1)) -
        tau (op V * wave V N (fun i => f (i+1))) • (1 : E →L[ℝ] E) := by
  unfold wave
  rw [sum_range_succ',show away V 0 = 1 from rfl,add_sub_cancel_right,mul_sum,map_sum,sum_smul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [away,smul_sub,mul_smul_comm,map_smul,smul_eq_mul,smul_smul]

omit [FiniteDimensional ℝ E] in
theorem wave_output (V : Rot E) (N : ℕ) (f : ℕ → ℝ) :
    tau (op V * wave V N (fun i => f (i+1))) =
      ∑ i ∈ range N, visit V i * f (i+1) := by
  rw [wave,mul_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm,visit]

variable [Nontrivial E]

theorem wave_trace (V : Rot E) (N : ℕ) (f : ℕ → ℝ) :
    tau (wave V (N+1) f) = f 0 := by
  rw [wave,sum_range_succ',map_add,map_sum]
  simp [map_smul,away_trace,show away V 0 = 1 from rfl,tau_one]

theorem wave_balance (V : Rot E) (N : ℕ) (f : ℕ → ℝ) :
    ‖frame (wave V (N+1) f)‖^2 + (∑ i ∈ range N, visit V i * f (i+1))^2 =
      (f 0)^2 + ‖frame (wave V N (fun i => f (i+1)))‖^2 := by
  have a := split_frame (wave V (N+1) f)
  rw [wave_trace,wave_next] at a
  have b := split_frame (op V * wave V N (fun i => f (i+1)))
  rw [frame_left] at b
  rw [← wave_output]
  linarith only [a,b]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
