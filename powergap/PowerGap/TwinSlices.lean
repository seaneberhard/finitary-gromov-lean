/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinShift

/-! Change of basis on the retained slots and on the contracted slots, in either order. -/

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

def retainedRows (V : Rot E) (a : s → D) (u : {k // k ∉ s} → D) :=
  ∑ x, twinKernel b V a x • v ((splitSet s D).symm (x,u))

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem twin_slices (V : Rot E) (a : s → D) (u : {k // k ∉ s} → D) :
    twinApply b v V ((splitSet s D).symm (a,u)) =
      twinApply b (retainedRows b s v V a) V u := by
  rw [twinApply,twinApply,← (splitSet s D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [retainedRows,smul_sum,smul_smul,twin_split]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

omit [FiniteDimensional ℝ E] in
theorem twin_slices_dot (V : Rot E) (a c : s → D) (i : D) :
    ∑ z, ⟪twinShift b v V ((splitSet s D).symm (c,z)),b i⟫ •
      V (twinShift b v V ((splitSet s D).symm (a,z))) =
    ∑ z, ⟪retainedRows b s v V c z,V (b i)⟫ • retainedRows b s v V a z := by
  have e (p : E) : ⟪V.symm p,b i⟫ = ⟪p,V (b i)⟫ := by
    rw [← V.inner_map_map (V.symm p) (b i),V.apply_symm_apply]
  simp only [twinShift,V.apply_symm_apply,e,twin_slices]
  exact twin_paired _ _ _ _ _

omit [FiniteDimensional ℝ E] [Fintype I] [DecidableEq D] in
theorem retained_pairs (V : Rot E) (a c : s → D) (z : {k // k ∉ s} → D) (u : E) :
    ⟪retainedRows b s v V c z,u⟫ • retainedRows b s v V a z =
      ∑ x, ∑ y, (twinKernel b V a x*twinKernel b V c y) •
       (⟪v ((splitSet s D).symm (y,z)),u⟫ • v ((splitSet s D).symm (x,z))) := by
  simp only [retainedRows,sum_inner,real_inner_smul_left,smul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [smul_smul,sum_mul,sum_smul]
  exact sum_congr rfl fun y _ => by ring_nf

end Sketch
end BGT.Gap.Power.Rotations
