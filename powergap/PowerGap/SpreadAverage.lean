/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadMirror
public import PowerGap.SpreadSmooth

/-! A near maximizer of the smoothed energy has very little mass in the moving subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]
variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem spread_base (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (p : P = forbidden J K Q) (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1)
    (dust : dR E*(tower t 1164810)⁻¹ ≤ δ) (ν : Law E) (V : Rot E) :
    law.mean (fun U => beam ν B (V⁻¹ (U⁻¹ x))) ≤
      law.mean (fun U => beam ν B (V⁻¹ (U⁻¹ (P.starProjection x)))) +
      (‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ)+δ) := by
  unfold beam
  rw [avg_switch,avg_switch law ν (fun U W => ‖B (W⁻¹ (V⁻¹ (U⁻¹ (P.starProjection x))))‖^2),← ν.mean_const (‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ)+δ),
    ← Law.mean_add]
  apply avg_mono
  intro W
  have n : ‖B*op W⁻¹*op V⁻¹‖ ≤ 1 := by
    have q := (norm_mul_le B (op W⁻¹)).trans
      (mul_le_mul nb (norm_op _) (norm_nonneg _) (by norm_num))
    exact (norm_mul_le _ _).trans (by simpa only [one_mul] using mul_le_mul q (norm_op V⁻¹) (norm_nonneg _) (by norm_num))
  have a := mirror_split big h s dim p nx n dust
  rw [frame_right,frame_right,add_assoc] at a
  exact a

theorem spread_ceiling (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (p : P = forbidden J K Q) (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1)
    (dust : dR E*(tower t 1164810)⁻¹ ≤ δ) (cp : μ.Compares H ε ε ε)
    (ep : 0 ≤ ε) (es : ε ≤ 1) (inside : ∀ i ∈ law.atoms, i.2⁻¹ ∈ H)
    (cap : ∀ y, beam ν B y ≤ a*‖y‖^2) :
    smoothBeam μ ν B x ≤ a*‖P.starProjection x‖^2 +
      ‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ)+δ+8*ε := by
  refine le_trans (b := law.mean (fun U => smoothBeam μ ν B (U⁻¹ x))+8*ε) ?_ ?_
  · rw [← law.mean_const (8*ε),← Law.mean_add]
    refine le_trans (law.mean_const _).symm.le ?_
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (spread_move cp ep es ν nb nx (inside i hi)) (law.pos _ hi)
  apply add_le_add_left
  unfold smoothBeam
  rw [avg_switch]
  apply Law.mean_le
  intro V
  refine (spread_base big h s dim p nx nb dust ν V).trans ?_
  rw [add_assoc (a*_)]
  refine add_le_add_left ?_ _
  apply Law.mean_le
  intro U
  simpa only [LinearIsometryEquiv.norm_map] using cap (V⁻¹ (U⁻¹ (P.starProjection x)))

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
