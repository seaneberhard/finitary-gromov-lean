/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadEnergy

/-! Convolving on the left by an almost invariant law flattens every directional energy. -/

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

theorem spread_contraction (nb : ‖B‖ ≤ 1) (x : E) : ‖B x‖ ≤ ‖x‖ :=
  (B.le_opNorm x).trans ((mul_le_mul_of_nonneg_right nb (norm_nonneg x)).trans_eq (one_mul _))

theorem spread_lip (nb : ‖B‖ ≤ 1) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1)
    (dist : ‖x-y‖ ≤ ε) : ‖B x‖^2 - ‖B y‖^2 ≤ 2*ε := by
  have a : ‖B x‖ - ‖B y‖ ≤ ε := (norm_sub_norm_le (B x) (B y)).trans
    (by rw [← map_sub];exact (spread_contraction nb _).trans dist)
  have p : 0 ≤ ε := (norm_nonneg _).trans dist
  have s := add_le_add ((spread_contraction nb x).trans nx) ((spread_contraction nb y).trans ny)
  linarith only [mul_le_mul_of_nonneg_right a (add_nonneg (norm_nonneg (B x)) (norm_nonneg (B y))),
    mul_le_mul_of_nonneg_left s p]

theorem beam_lip (ν : Law E) (nb : ‖B‖ ≤ 1) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1)
    (dist : ‖x-y‖ ≤ ε) : beam ν B x - beam ν B y ≤ 2*ε := by
  rw [sub_le_iff_le_add,beam,beam,← ν.mean_const (2*ε),← Law.mean_add]
  apply avg_mono
  intro U
  rw [← sub_le_iff_le_add]
  exact spread_lip (ε := ε) (x := U⁻¹ x) (y := U⁻¹ y) nb (by rwa [LinearIsometryEquiv.norm_map])
    (by rwa [LinearIsometryEquiv.norm_map])
    (by rwa [← map_sub,LinearIsometryEquiv.norm_map])

theorem spread_move [FiniteDimensional ℝ E] (h : μ.Compares H ε ε ε) (p : 0 ≤ ε) (s : ε ≤ 1)
    (ν : Law E) (nb : ‖B‖ ≤ 1) (nx : ‖x‖ ≤ 1) (u : U ∈ H) :
    smoothBeam μ ν B x ≤ smoothBeam μ ν B (U x) + 8*ε := by
  let f := fun V : Rot E => beam ν B (V⁻¹ (U x))
  have small (V : Rot E) : |f V| ≤ 1 :=
    beam_unit ν nb (by simpa only [LinearIsometryEquiv.norm_map] using nx)
  have shift (V W : Rot E) (z : ‖op V-op W‖ ≤ ε) : f V-f W ≤ 2*ε := by
    apply beam_lip (x := V⁻¹ (U x)) (y := W⁻¹ (U x)) ν nb (by simpa only [LinearIsometryEquiv.norm_map] using nx)
      (by simpa only [LinearIsometryEquiv.norm_map] using nx)
    have k : ‖op V⁻¹ - op W⁻¹‖ ≤ ε := by
      rwa [← adj_op_inv V,← adj_op_inv W,← map_sub,adjoint.norm_map]
    exact ((op V⁻¹ - op W⁻¹).le_opNorm (U x)).trans
      ((mul_le_mul k (by rwa [LinearIsometryEquiv.norm_map] : ‖U x‖ ≤ 1) (norm_nonneg _) p).trans_eq
        (mul_one _))
  have a := h.scalar p u small shift (by positivity)
  have eq (V : Rot E) : f (U*V) = beam ν B (V⁻¹ x) := by
    unfold f
    rw [mul_inv_rev,show (V⁻¹ * U⁻¹) (U x) = V⁻¹ (U⁻¹ (U x)) from rfl,
      show U⁻¹ (U x) = x from U.symm_apply_apply _]
  simp_rw [eq] at a
  change μ.mean (fun V => beam ν B (V⁻¹ x)) ≤ μ.mean f + 8*ε
  linarith only [a,mul_le_mul_of_nonneg_right s p]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
