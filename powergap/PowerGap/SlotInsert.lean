/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarBasis

/-! Insert a pair tensor involving a distinguished slot. The remaining coordinates carry a tensor of order two less. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

abbrev Tail (j : I) (D : Type) := EuclideanSpace ℝ ({i // i ≠ j} → D)

def tails (j : I) (D : Type) [Fintype D] :
    OrthonormalBasis ({i // i ≠ j} → D) ℝ (Tail j D) :=
  EuclideanSpace.basisFun _ _

variable {j k : I} {M N : E ⊗[ℝ] E}

def insertVec (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) (x : I → D) :=
  ⟪X,tails j D ((splitAt j D x).2)⟫ • mat M (b (x j))

def insertPair (j : I) (M : E ⊗[ℝ] E) : Tail j D →ₗ[ℝ] E ⊗[ℝ] F where
  toFun X := pack c (insertVec b j M X)
  map_add' := by
    intro X Y
    simp only [pack,insertVec,inner_add_left,add_smul,add_tmul,sum_add_distrib]
  map_smul' := by
    intro a X
    simp only [pack,insertVec,real_inner_smul_left,RingHom.id_apply,smul_sum,
      ← smul_smul,smul_tmul']

theorem insert_entry (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) (x : I → D) :
    mat (insertPair b c j M X) (c x) =
      ⟪X,tails j D (splitAt j D x).2⟫ • mat M (b (x j)) :=
  pack_at c (insertVec b j M X) x

theorem insert_inner (j : I) (M N : E ⊗[ℝ] E) (X Y : Tail j D) :
    ⟪insertPair b c j M X,insertPair b c j N Y⟫ = ⟪X,Y⟫ * ⟪M,N⟫ := by
  rw [pair_inner c]
  simp only [insert_entry,real_inner_smul_left,real_inner_smul_right]
  have e : ∀ x : I → D, (splitAt j D x).1 = x j := fun _ => rfl
  rw [← (tails j D).sum_inner_mul_inner X Y,pair_inner b,sum_mul]
  simp only [mul_sum]
  rw [sum_comm,← Fintype.sum_prod_type' (fun a y =>
    (⟪X,tails j D y⟫*⟪tails j D y,Y⟫)*⟪mat M (b a),mat N (b a)⟫)]
  refine Fintype.sum_equiv (splitAt j D) _ _ fun x => ?_
  rw [e,real_inner_comm Y]
  ring

theorem insert_norm (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) :
    ‖insertPair b c j M X‖ = ‖X‖ * ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,insert_inner,real_inner_self_eq_norm_sq X,
    real_inner_self_eq_norm_sq M,mul_pow]

theorem insert_test (j : I) (M : E ⊗[ℝ] E) (y : {i // i ≠ j} → D) (T : E ⊗[ℝ] F) :
    ⟪insertPair b c j M (tails j D y),T⟫ =
      ⟪M,reframe (splitAt j D) b (fun x => mat T (c x)) y⟫ := by
  classical
  rw [pair_inner c,pair_inner b]
  simp only [insert_entry,real_inner_smul_left,reframe,pack_at]
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have e (z : {i // i ≠ j} → D) : (splitAt j D).symm (i,z) j = i :=
    congrArg Prod.fst ((splitAt j D).apply_symm_apply (i,z))
  simp [OrthonormalBasis.inner_eq_ite,e]

end Sketch
end BGT.Gap.Power.Rotations
