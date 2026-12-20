/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JoinedSum
public import PowerGap.JoinedLoop
public import PowerGap.ShieldedRule

/-! A signed summation of the differentiated tests removes the square root loss in the ambient dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

variable [Nontrivial E] {c : ℝ}

set_option maxHeartbeats 1000000 in
theorem joined_collected (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (s : ScalarList J K) (p : Shield Q (units4 J K) P ε)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (y : ‖B‖ ≤ 1) (small : 10*k+17 ≤ momentOrder t (finrank ℝ E))
    (cp : 0 < c) (fit : c ≤ dR E) :
    |law.mean (fun U => loopSum (screen P (units4 J K)) B X (spun Z U) k *
      fullDiff b (units4 J K) P B X (spun Z U) k)| ≤
      8*dR E*(tower t 1164770)⁻¹ + 8*(dR E)⁻¹*((k+1:ℝ)*(k+2)*16*(dR E)⁻¹*(dR E/c)) := by
  let T (i j : I) := crossGen (b i) (b j)
  let H (i j : I) := tiltGen (units4 J K) P (T i j)
  let A (i j : I) (U : Rot E) := tau (B*T i j*altWord X (spun Z U) k)
  have tc (i j : I) : ‖T i j‖ ≤ 1 := cross_bound (b.orthonormal.1 i) (b.orthonormal.1 j)
  have tan (i j : I) : Tangent Q J K (H i j) := p.tangent s (cross_skew _ _) (tc i j)
  have thin (U : Rot E) : Thin (∑ i, ∑ j, A i j U • H i j) (dR E)⁻¹ :=
    tilted_trace_thin b (units4_bound s) p.bound y (alt_small x (spun_small z U) k)
  obtain ⟨v,u,w⟩ := joined_loop_weight (k := k) tan big dim x z y
    (screen_bound p.bound (units4_bound s)) (inv_nonneg.mpr (dR_nonneg E)) thin (by omega)
  refine joined_double b law _ (fun i j U => v i j U * A i j U) ?_ ?_
  · intro i j
    exact ((u i j).mul ((tan i j).trace big dim x z (mul_small y (tc i j)) k) big).mean big a
      ((tan i j).admissible _) (by omega)
  intro U
  have dp := dR_pos (E := E)
  exact (w U).trans (le_mul_of_one_le_right (by positivity) ((one_le_div cp).mpr fit))

end Sketch
end BGT.Gap.Power.Rotations
