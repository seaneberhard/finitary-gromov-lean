/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramBounds

/-! Stacking the blocks of a matrix series turns its column sum into the Gram matrix of one rectangular map. The stacking operation commutes with linear combinations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace ContinuousLinearMap TensorProduct
variable {I : Type} [Fintype I]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (e : OrthonormalBasis I ℝ F)

def stacked (A : I → X →L[ℝ] Y) : X →L[ℝ] Y ⊗[ℝ] F :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun x => ∑ i, A i x ⊗ₜ[ℝ] e i
    map_add' := by intro x y; simp only [map_add,add_tmul,sum_add_distrib]
    map_smul' := by intro c x; simp only [map_smul,smul_tmul',RingHom.id_apply,smul_sum]
  } : X →ₗ[ℝ] Y ⊗[ℝ] F)

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ F] in
theorem stacked_apply (A : I → X →L[ℝ] Y) (x : X) :
    stacked e A x = ∑ i, A i x ⊗ₜ[ℝ] e i := rfl

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ F] in
theorem stacked_entry (A : I → X →L[ℝ] Y) (x : X) (y : Y) (i : I) :
    ⟪stacked e A x,y ⊗ₜ[ℝ] e i⟫ = ⟪A i x,y⟫ := by
  classical
  simp [stacked_apply,sum_inner,inner_tmul,OrthonormalBasis.inner_eq_ite]

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ F] in
theorem stacked_pair (A : I → X →L[ℝ] Y) (x y : X) :
    ⟪stacked e A x,stacked e A y⟫ = ∑ i, ⟪A i x,A i y⟫ := by
  rw [stacked_apply e A y,inner_sum]
  simp only [stacked_entry]

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ F] in
theorem stacked_norm (A : I → X →L[ℝ] Y) (x : X) :
    ‖stacked e A x‖^2 = ∑ i, ‖A i x‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,stacked_pair]

omit [MeasurableSpace F] [BorelSpace F] in
theorem stacked_energy (A : I → X →L[ℝ] Y) :
    ‖vec (stacked e A)‖^2 = ∑ i, ‖vec (A i)‖^2 := by
  let b := stdOrthonormalBasis ℝ X
  simp only [vec_norm b,stacked_norm]
  exact sum_comm

omit [MeasurableSpace F] [BorelSpace F] in
theorem stacked_gram (A : I → X →L[ℝ] Y) :
    columns A = vec (leftGram (stacked e A)) := by
  apply TensorProduct.ext_iff_inner_right.mpr
  intro x y
  rw [← mat_inner,← mat_inner,mat_vec,leftGram_self,stacked_pair,columns_eval]

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ F] in
theorem stacked_series (A : I → I → X →L[ℝ] Y) (h : F) :
    stacked e (fun i => seriesAt e (A i) h) =
      seriesAt e (fun j => stacked e (fun i => A i j)) h := by
  ext x
  simp only [seriesAt,stacked_apply,_root_.sum_apply,_root_.smul_apply,
    sum_tmul,smul_tmul',smul_sum]
  exact sum_comm

end Sketch
end BGT.Gap.Power.Rotations
