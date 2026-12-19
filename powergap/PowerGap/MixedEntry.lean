/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ReflectedEntry

/-! A mixed correlation is a commutator entry for two reflected differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {Q L : Submodule ℝ E} {p w a c : E}

def offLine (J K M : E →L[ℝ] E) (x : E) :=
  (fieldLine J K x)ᗮ.starProjection (M x)

theorem bracket_at {p w : E}
    (b : B p = 0) (i : A p = (2:ℝ) • a) (j : adjoint B w = (2:ℝ) • c) :
    ⟪lieDelta A B p,w⟫ = -(4:ℝ) * ⟪a,c⟫ := by
  rw [lieDelta,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    b,map_zero,zero_sub,inner_neg_left,← adjoint_inner_right,i,j,
    real_inner_smul_right,real_inner_smul_left]
  ring

theorem swap_vanish (m : fieldLine J K x ≤ (fieldLine J K p)ᗮ)
    (a : fieldLine J K w ≤ (fieldLine J K p)ᗮ) (b : M p ∈ (fieldLine J K x)ᗮ) :
    back (lineSwap J K w x) (reflectGap (fieldLine J K x) M) p = 0 := by
  have i := perp_symmetry (field_sub a m) (fieldLine_self _ _ _)
  rw [back_at,lineSwap,negateOn_fix i,
    reflect_zero (perp_symmetry m (fieldLine_self _ _ _)) b,map_zero]

theorem bracket_mixed (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      bracketEntry (back g (reflectGap (fieldLine J K x) M))
        (back k (reflectGap (fieldLine J K x) M)) p w R S =
        -(4:ℝ) * ⟪R.symm (offLine J K M x),S.symm (offLine J K (adjoint M) x)⟫ := by
  let L := fieldLine J K x
  have h : 12*(finrank ℝ (lineGuard Q L M)+8) < finrank ℝ E := by
    have i := guard_rank Q L M
    have l : finrank ℝ L ≤ 4 := line_rank_le _ _ _
    omega
  obtain ⟨p,w,e,u,v,y,z⟩ := pair_perp s R S (lineGuard Q L M)
    (show Q ≤ _ from le_trans le_sup_left le_sup_left) h
  have m := fieldLine_self J K x
  obtain ⟨u₁,u₂,u₃,_,_⟩ := guard_orthogonal m u
  obtain ⟨v₁,v₂,_,v₄,_⟩ := guard_orthogonal m v
  obtain ⟨_,y₂,_,_,y₅⟩ := guard_orthogonal m y
  refine ⟨p,w,lineSwap J K (R p) x,lineSwap J K (S w) x,e,field_sign s (field_sub u₁ f),
    field_sign s (field_sub v₁ f),?_⟩
  unfold bracketEntry
  apply bracket_at
  · rw [back_at,swap_vanish (perp_symmetry y₂) z (y₅ _ (fieldLine_self _ _ _)),map_zero]
  · rw [back_at,swap_reflect s (by rw [R.norm_map,e.left,n]) u₂ u₃,map_smul]
    rfl
  · rw [adj_back,adj_back,adj_reflect,back_at,
      swap_reflect s (by rw [S.norm_map,e.right,n]) v₂ v₄,map_smul]
    rfl

end Sketch
end BGT.Gap.Power.Rotations
