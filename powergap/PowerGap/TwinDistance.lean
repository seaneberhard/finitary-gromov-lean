/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinRows

/-! A change in the initial unit tensor changes its reduced density by at most twice as much. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {X A B D E : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem mixedMass_bound (e : X ≃ A × B) (v w : X → E) :
    mixedMass e v w ≤ (∑ x, ‖v x‖^2)*(∑ x, ‖w x‖^2) := by
  rw [← e.symm.sum_comp (fun x => ‖v x‖^2),← e.symm.sum_comp (fun x => ‖w x‖^2),
    Fintype.sum_prod_type,Fintype.sum_prod_type,sum_mul_sum,mixedMass,Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
  have q : ‖mixedRows e v w (a,c)‖ ≤
      ∑ z : B, ‖v (e.symm (a,z))‖ * ‖w (e.symm (c,z))‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_tmul,le_refl]
  exact (pow_le_pow_left₀ (norm_nonneg _) q 2).trans (sum_mul_sq_le_sq_mul_sq univ _ _)

variable {I F : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def twinMixed (b : OrthonormalBasis D ℝ E) (s : Finset I) (v w : (I → D) → E)
    (x : Twin s → D) : E :=
  mat (mixedRows (splitSet s D) v w (twinEquiv s D x).1) (b (twinEquiv s D x).2)

theorem twin_mixed_norm (b : OrthonormalBasis D ℝ E) (s : Finset I)
    (c : OrthonormalBasis (Twin s → D) ℝ F) (v w : (I → D) → E) :
    ‖pack c (twinMixed b s v w)‖^2 = mixedMass (splitSet s D) v w := by
  rw [pack_norm,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [mixedMass,twinMixed,Equiv.apply_symm_apply,pair_norm b]

theorem twin_distance (b : OrthonormalBasis D ℝ E) (s : Finset I)
    (c : OrthonormalBasis (Twin s → D) ℝ F) (v w : (I → D) → E)
    (nv : ∑ x, ‖v x‖^2 ≤ 1) (nw : ∑ x, ‖w x‖^2 ≤ 1) :
    ‖pack c (twinRows b s v) - pack c (twinRows b s w)‖ ≤ 2*√(∑ x, ‖v x-w x‖^2) := by
  let f := fun x => v x-w x
  have e : pack c (twinRows b s v) - pack c (twinRows b s w) =
      pack c (twinMixed b s f v) + pack c (twinMixed b s w f) := by
    apply mat_injective
    ext z
    rw [← c.sum_repr' z,map_sum,map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul,map_smul]
    congr 1
    simp only [map_sub,map_add,sub_apply,add_apply,pack_at,twinRows,twinMixed,mixedRows_basis,
      f,inner_sub_left,smul_sub,sub_smul,sum_sub_distrib]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),twin_mixed_norm]
    exact (mixedMass_bound _ _ _).trans (mul_le_of_le_one_right (by positivity) nv)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),twin_mixed_norm]
  exact (mixedMass_bound _ _ _).trans (mul_le_of_le_one_left (by positivity) nw)

end Sketch
end BGT.Gap.Power.Rotations
