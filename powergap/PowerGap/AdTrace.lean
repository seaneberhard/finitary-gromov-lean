/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceAlternative

/-! Conjugation on Hilbert-Schmidt coordinates has trace equal to the square of the ordinary real trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

def adRot : Rot E →* Rot (E ⊗[ℝ] E) where
  toFun V := congrIsometry V V
  map_one' := congrIsometry_refl_refl
  map_mul' V U := by
    ext x
    apply mat_injective
    change mat (congrIsometry (V*U) (V*U) x) =
      mat (congrIsometry V V (congrIsometry U U x))
    rw [mat_act,mat_act,mat_act,act_mul]

theorem ad_vec (V : Rot E) (X : E →L[ℝ] E) :
    adRot V (vec X) = vec (act V X) := by
  apply mat_injective
  change mat (congrIsometry V V (vec X)) = _
  rw [mat_act,mat_vec,mat_vec]

theorem ad_frame (V : Rot E) (X : E →L[ℝ] E) :
    adRot V (frame X) = frame (act V X) := by
  rw [frame,frame,map_smul,ad_vec]

theorem ad_word (V U : Rot E) :
    adRot V (frame (op U)) = frame (op (V*U*V⁻¹)) := by
  rw [ad_frame,act,map_mul op,map_mul op]

theorem ad_trace (V : Rot E) : realTr (op (adRot V)) = realTr (op V)^2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis (b.tensorProduct b),realTr_basis b,sq,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply']
  change ⟪congrIsometry V V (b i ⊗ₜ[ℝ] b j),b i ⊗ₜ[ℝ] b j⟫ = _
  rw [congrIsometry_apply,congr_tmul,inner_tmul]
  rfl

theorem ad_pair (V U : Rot E) :
    realTr (adjoint (op (adRot V))*op (adRot U)) = realTr (op (V⁻¹*U))^2 := by
  rw [adj_op_inv,← map_mul op,← map_inv adRot,← map_mul adRot,ad_trace]

theorem ad_pair_symm (V U : Rot E) :
    realTr (op (V⁻¹*U))^2 = realTr (op (U⁻¹*V))^2 := by
  rw [← realTr_adj,adj_op_inv,mul_inv_rev,inv_inv]

end Sketch
end BGT.Gap.Power.Rotations
