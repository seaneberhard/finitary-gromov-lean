/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinRows

/-! The product change of basis on the variables that are summed out is orthogonal. -/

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

def twinKernel (V : Rot E) (x y : I → D) : ℝ := ∏ i, ⟪V (b (x i)),b (y i)⟫

omit [FiniteDimensional ℝ E] in
theorem twin_delta (V : Rot E) (y z : I → D) :
    ∑ x, twinKernel b V x y * twinKernel b V x z = diag y z := by
  classical
  simp only [twinKernel,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => ⟪V (b a),b (y i)⟫ * ⟪V (b a),b (z i)⟫),← diag_prod]
  refine prod_congr rfl fun i _ => ?_
  have h := (b.map V).sum_inner_mul_inner (b (y i)) (b (z i))
  rw [OrthonormalBasis.inner_eq_ite] at h
  exact (sum_congr rfl fun a _ => by
    rw [real_inner_comm _ (b (y i))]
    rfl).trans h

omit [DecidableEq D] [FiniteDimensional ℝ E] in
theorem twin_split (V : Rot E) (x y : (s → D) × ({k // k ∉ s} → D)) :
    twinKernel b V ((splitSet s D).symm x) ((splitSet s D).symm y) =
      twinKernel b V x.1 y.1 * twinKernel b V x.2 y.2 := by
  let e := splitSet s D
  have f (u) (k : s) : e.symm u k = u.1 k :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply u)) k
  have g (u) (k : {i // i ∉ s}) : e.symm u k = u.2 k :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply u)) k
  change twinKernel b V (e.symm x) (e.symm y) = _
  unfold twinKernel
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)]
  simp only [f,g]
  congr 2
  ext
  simp

omit [DecidableEq D] [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] in
theorem twin_expand (V : Rot E) (x y : Twin s → D) :
    twinKernel b V x y =
      (twinKernel b V (twinEquiv s D x).1.1 (twinEquiv s D y).1.1 *
       twinKernel b V (twinEquiv s D x).1.2 (twinEquiv s D y).1.2) *
       ⟪V (b (twinEquiv s D x).2),b (twinEquiv s D y).2⟫ := by
  unfold twinKernel
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
