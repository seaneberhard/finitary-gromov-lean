/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinSlices
public import PowerGap.TwinDistance

/-! Rotating the reduced density is equivalent to rotating the full tensor before discarding the other slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

open TensorProduct ContinuousLinearMap Submodule

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (s : Finset I) (v : (I → D) → E)

omit [DecidableEq D] in
theorem twin_apply_expand (V : Rot E) (x : Twin s → D) :
    twinApply b (twinRows b s v) V x =
      ∑ a, ∑ c, (twinKernel b V (twinEquiv s D x).1.1 a *
        twinKernel b V (twinEquiv s D x).1.2 c) •
        mat (mixedRows (splitSet s D) v v (a,c)) (V (b (twinEquiv s D x).2)) := by
  rw [twinApply,← (twinEquiv s D).symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  simp only [twin_expand b s,twinRows,Equiv.apply_symm_apply,mul_smul]
  have h (q : E) (T : E →L[ℝ] E) :
      ∑ i, ⟪q,b i⟫ • T (b i) = T q := by
    conv => rhs; rw [← b.sum_repr' q,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,real_inner_comm]
  rw [← smul_sum,← smul_sum,h]

theorem twin_equivariant (V : Rot E) (x : Twin s → D) :
    V (twinRows b s (twinShift b v V) x) = twinApply b (twinRows b s v) V x := by
  rw [twin_apply_expand b s,twinRows,mixedRows_basis,map_sum]
  simp only [map_smul,twin_slices_dot b s v V,retained_pairs]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← smul_sum]
  congr 1
  simp only [mixedRows,mat_pure,map_sum,_root_.sum_apply,InnerProductSpace.rankOne_apply]

omit [DecidableEq D] [FiniteDimensional ℝ E] in
theorem twin_change (V : Rot E) (x : I → D) :
    ‖v x-twinShift b v V x‖ = ‖entryLoss b v V x‖ := by
  rw [← V.norm_map (v x-_)]
  simp only [map_sub,twinShift,V.apply_symm_apply,entryLoss,twinApply,test,twinKernel]
  exact norm_sub_rev _ _

theorem twin_motion {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (c : OrthonormalBasis (I → D) ℝ F)
    (d : OrthonormalBasis (Twin s → D) ℝ G)
    (V : Rot E) (norm : ∑ x, ‖v x‖^2 ≤ 1) :
    ‖pack d (twinRows b s v)-rotateFirst b d V (pack d (twinRows b s v))‖ ≤
      2*‖pack c v-rotateFirst b c V (pack c v)‖ := by
  have h := twin_distance b s d v (twinShift b v V) norm
    ((twinShift_norm b v V).le.trans norm)
  simp_rw [twin_change b v V] at h
  rw [← displacement b c,Real.sqrt_sq (norm_nonneg _)] at h
  refine le_trans ?_ h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [displacement,pair_norm d]
  refine sum_le_sum fun x _ => ?_
  simp only [map_sub,sub_apply,pack_at]
  change ‖twinApply b (twinRows b s v) V x - V (twinRows b s v x)‖^2 ≤ _
  rw [← twin_equivariant,← map_sub,V.norm_map,norm_sub_rev]

end Sketch
end BGT.Gap.Power.Rotations
