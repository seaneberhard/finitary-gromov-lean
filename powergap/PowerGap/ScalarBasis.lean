/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RemovalBudget

/-! An orthonormal basis for the allowed pair tensors, including the real and complex degeneracies. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K : E →L[ℝ] E} {V : Rot E}

def coeffs (J K : E →L[ℝ] E) : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] E ⊗[ℝ] E where
  toFun x := vec ((x.1 • (1:E →L[ℝ] E) + x.2.1 • J) + x.2.2.1 • K + x.2.2.2 • (J*K))
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,add_smul,vec_add]
    abel
  map_smul' := by
    intro a x
    simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,vec_add,vec_smul,
      RingHom.id_apply,smul_eq_mul]

def pairSpace (J K : E →L[ℝ] E) := LinearMap.range (coeffs J K)

theorem pair_dim (J K : E →L[ℝ] E) : finrank ℝ (pairSpace J K) ≤ 4 := by
  refine (LinearMap.finrank_range_le (coeffs J K)).trans ?_
  simp [Module.finrank_prod]

abbrev UnitIndex (J K : E →L[ℝ] E) := Fin (finrank ℝ (pairSpace J K))

def unitTensor (J K : E →L[ℝ] E) (i : UnitIndex J K) : E ⊗[ℝ] E :=
  ↑(stdOrthonormalBasis ℝ (pairSpace J K) i)

theorem unit_inner (J K : E →L[ℝ] E) (i j : UnitIndex J K) :
    ⟪unitTensor J K i,unitTensor J K j⟫ = if i = j then 1 else 0 :=
  (stdOrthonormalBasis ℝ (pairSpace J K)).inner_eq_ite i j

theorem unit_norm (J K : E →L[ℝ] E) (i : UnitIndex J K) :
    ‖unitTensor J K i‖ = 1 := (stdOrthonormalBasis ℝ (pairSpace J K)).orthonormal.norm_eq_one _

theorem unit_span {T : E ⊗[ℝ] E} (h : ∀ i, ⟪unitTensor J K i,T⟫ = 0) :
    PairHarmonic J K T := by
  intro x y z w
  let b := stdOrthonormalBasis ℝ (pairSpace J K)
  let v : pairSpace J K := ⟨coeffs J K (x,y,z,w),⟨_,rfl⟩⟩
  change ⟪(v:E ⊗[ℝ] E),T⟫ = _
  rw [← b.sum_repr' v,Submodule.coe_sum,sum_inner]
  exact sum_eq_zero fun i _ => by
    rw [Submodule.coe_smul_of_tower,real_inner_smul_left,show ⟪(b i:E ⊗[ℝ] E),T⟫ = 0 from h i,mul_zero]

theorem unit_flat (jk : ScalarList J K) (i : UnitIndex J K) :
    √(finrank ℝ E:ℝ)*‖mat (unitTensor J K i)‖ ≤ 1 := by
  have m : unitTensor J K i ∈ pairSpace J K :=
    (stdOrthonormalBasis ℝ (pairSpace J K) i).prop
  obtain ⟨⟨x,y,z,w⟩,e⟩ := m
  have a : Scaled (mat (unitTensor J K i)) := by
    rw [← e]
    change Scaled (mat (vec _))
    rw [mat_vec]
    exact jk.scaled _ _ _ _
  exact a.hs.trans_eq (by rw [vec_mat,unit_norm])

theorem unit_fixed (j : J*op V = op V*J) (k : K*op V = op V*K) (i : UnitIndex J K) :
    congrIsometry V V (unitTensor J K i) = unitTensor J K i := by
  have m : unitTensor J K i ∈ pairSpace J K :=
    (stdOrthonormalBasis ℝ (pairSpace J K) i).prop
  obtain ⟨⟨x,y,z,w⟩,e⟩ := m
  apply mat_injective
  rw [mat_act,act,← e]
  have c : J*K*op V = op V*(J*K) := by rw [mul_assoc,k,← mul_assoc,j,mul_assoc]
  have d : mat (coeffs J K (x,y,z,w)) * op V = op V * mat (coeffs J K (x,y,z,w)) := by
    change mat (vec _) * op V = op V * mat (vec _)
    rw [mat_vec]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,c,j,k]
  rw [← d,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

omit [FiniteDimensional ℝ E] in
theorem central_rel {A : Type} [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}
    (a : Central s U J) (v : V ∈ relatives s U) : J*op V = op V*J := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp v
  exact a.rebase (Subset.rfl) (mem_product.mp h).1 _ (mem_product.mp h).2

end Sketch
end BGT.Gap.Power.Rotations
