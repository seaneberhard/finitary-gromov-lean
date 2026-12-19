/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwiceSmall

/-! After two cuts the operator norm of the harmonic projection has the required bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}


variable {m : ℝ}

theorem TwiceSpread.final_projection (a : TwiceSpread L l m r) (rank : finrank ℝ Q ≤ r)
    (hz : Z ∈ Lᗮ) (small : m*‖firstOp Q.starProjection Z‖ ≤ 1/10)
    (hw : W = firstOp Qᗮ.starProjection Z)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2) :
    ‖firstOp Q.starProjection Z‖ ≤ 1/100 ∧ ‖L.starProjection W‖ ≤ 1/100 ∧
      √(finrank ℝ E:ℝ)*‖mat (Lᗮ.starProjection W)‖ ≤ 8/5 := by
  have p : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 100).trans a.large
  have k : l * ‖L.starProjection W‖ ≤ 1/100 := by
    have y := mul_le_mul_of_nonneg_left (a.pair rank hz hw rfl) p
    linarith only [y,small,mul_le_mul_of_nonneg_right a.square (norm_nonneg (L.starProjection W))]
  refine ⟨?_,(le_mul_of_one_le_left (norm_nonneg _) a.positive).trans k,?_⟩
  · linarith only [small,mul_le_mul_of_nonneg_right a.large (norm_nonneg (firstOp Q.starProjection Z))]
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  have v := (a.spread (L.starProjection W) (L.orthogonalProjectionOnto W).prop).trans k
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add flat v).trans (by norm_num)

theorem twice_restore (L : Submodule ℝ (E ⊗[ℝ] F)) (Q : Submodule ℝ E)
    (hw : Z = Lᗮ.starProjection W) (hy : T = firstOp Qᗮ.starProjection Z)
    (a : ‖L.starProjection W‖ ≤ 1/1000) (b : ‖firstOp Q.starProjection Z‖ ≤ 1/100)
    (c : ‖L.starProjection T‖ ≤ 1/100) (d : ‖Lᗮ.starProjection T‖ ≤ 3/5) :
    ‖W‖ ≤ 2/3 := by
  have j := norm_le_norm_sub_add W (L.starProjection W)
  have k := norm_le_norm_sub_add Z (firstOp Q.starProjection Z)
  have m := norm_le_norm_sub_add T (L.starProjection T)
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply] at hw d
  rw [← hw] at j
  rw [← first_orth,← hy] at k
  linarith only [j,k,m,a,b,c,d]

end Sketch
end BGT.Gap.Power.Rotations
