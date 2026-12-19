/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramIncluded

/-! Projecting the output and the selected input slots in real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def outputRows (S : Finset I) (x : (S → D) × D) (y : Vacant S → D) :=
  ⟪v ((splitSet S D).symm (x.1,y)), b x.2⟫

omit [DecidableEq D] in
theorem output_mass (S : Finset I) :
    mass (outputRows b v S) = purity (splitSet S D) v := by
  have e (x y : S → D) (i j : D) :
      pair (outputRows b v S) (outputRows b v S) (x,i) (y,j) =
        ⟪mat (mixedRows (splitSet S D) v v (x,y)) (b j), b i⟫ := by
    rw [pair,mixedRows_basis,sum_inner]
    exact sum_congr rfl fun z _ => by rw [real_inner_smul_left,mul_comm];rfl
  rw [← mixedMass_self,mixedMass,Fintype.sum_prod_type,mass,area,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [energy,Fintype.sum_prod_type,e]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm,pair_norm b]
  exact sum_congr rfl fun j _ => b.sum_sq_inner_left _

omit [Fintype I] [Fintype D] in
theorem split_walsh (q : Finset D) (S : Finset I) (x : S → D) (y : Vacant S → D) :
    walshMask q S ((splitSet S D).symm (x,y)) = mask q x := by
  rw [walshMask,prod_subtype _ (p := fun j => j ∈ S) (fun _ => Iff.rfl),mask]
  have h := (splitSet S D).apply_symm_apply (x,y)
  exact prod_congr rfl fun i _ => congrArg (fun p => gate q (p.1 i)) h

theorem scalar_purity (S : Finset I) (h : Aligned b q P) :
    values q (scalars b v) (insertNone S) =
      purity (splitSet S D) (screened q S (Pᗮ.starProjection ∘ v)) := by
  rw [← output_mass b,values,pureCut]
  refine mass_equiv ((rowSlots S D).trans (Equiv.prodComm _ _)) (colSlots S D) fun x y => ?_
  have k : (splitSet (insertNone S) D).symm (x,y) none = (rowSlots S D x).1 :=
    congrArg (fun p => p.1 (included S none)) ((splitSet (insertNone S) D).apply_symm_apply (x,y))
  have a (u w : E) : ⟪Pᗮ.starProjection u,w⟫ = ⟪u,Pᗮ.starProjection w⟫ :=
    Pᗮ.starProjection_isSymmetric u w
  simp only [table,layout,scalars,mask_option,k,split_option,outputRows,screened,split_walsh,
    Equiv.trans_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,
    Function.comp_apply,real_inner_smul_left,a]
  rw [h,real_inner_smul_right]
  ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
