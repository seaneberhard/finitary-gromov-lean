/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinKernel

/-! Orthogonal coordinates on a contracted factor disappear in a bilinear sum. -/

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

def twinApply (V : Rot E) (x : I → D) := ∑ y, twinKernel b V x y • v y

def twinShift (V : Rot E) (x : I → D) := V.symm (twinApply b v V x)

omit [FiniteDimensional ℝ E] in
theorem twin_bilinear (V : Rot E) {H : Type} [AddCommGroup H] [Module ℝ H]
    (w : (I → D) → (I → D) → H) :
    ∑ x, ∑ y, ∑ z, (twinKernel b V x y * twinKernel b V x z) • w y z = ∑ y, w y y := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp_rw [← sum_smul,twin_delta,diag,ite_smul,one_smul,zero_smul]
  simp

omit [FiniteDimensional ℝ E] in
theorem twin_paired (V : Rot E) (w : (I → D) → E) (a : E) :
    ∑ x, ⟪twinApply b v V x,a⟫ • twinApply b w V x = ∑ y, ⟪v y,a⟫ • w y := by
  simp only [twinApply,sum_inner,real_inner_smul_left,sum_smul]
  simp only [smul_sum,smul_smul]
  have h := twin_bilinear b V (fun y z => ⟪v y,a⟫ • w z)
  simp only [smul_smul] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by ring_nf

omit [FiniteDimensional ℝ E] in
theorem twinShift_norm (V : Rot E) :
    ∑ x, ‖twinShift b v V x‖^2 = ∑ x, ‖v x‖^2 := by
  simp only [twinShift,V.symm.norm_map,← real_inner_self_eq_norm_sq,twinApply,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  have h := twin_bilinear b V (fun y z => ⟪v y,v z⟫)
  simp only [smul_eq_mul] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by rw [real_inner_comm (v z)]; ring

end Sketch
end BGT.Gap.Power.Rotations
