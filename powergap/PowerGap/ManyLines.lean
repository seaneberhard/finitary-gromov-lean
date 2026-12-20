/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FieldReflection

/-! Choose orthogonal field lines one at a time. Each new line costs at most four real dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

theorem perp_unit (r : finrank ℝ P < finrank ℝ E) :
    ∃ x ∈ Pᗮ, ‖x‖ = 1 := by
  have w := P.finrank_add_finrank_orthogonal
  let i : Fin (finrank ℝ Pᗮ) := ⟨0,by omega⟩
  let b := stdOrthonormalBasis ℝ Pᗮ
  exact ⟨b i,(b i).prop,b.orthonormal.norm_eq_one i⟩

theorem many_lines {I : Type} (s : ScalarList J K) (F : Finset I)
    (dim : finrank ℝ P + 4*F.card ≤ finrank ℝ E) :
    ∃ f : I → E, (∀ i ∈ F, f i ∈ Pᗮ ∧ ‖f i‖ = 1) ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → fieldLine J K (f i) ≤ (fieldLine J K (f j))ᗮ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | insert i F hi ih =>
    rw [card_insert_of_notMem hi] at dim
    obtain ⟨f,h,g⟩ := ih (by omega)
    let W := F.sup fun j => fieldLine J K (f j)
    have r : finrank ℝ W ≤ F.card*4 :=
      rank_sup_bound F _ 4 (fun j => line_rank_le _ _ (f j))
    have a := add_rank_bound P W
    obtain ⟨v,hv,n⟩ := perp_unit (P := P ⊔ W) (by omega)
    have p : v ∈ Pᗮ := orthogonal_le (show P ≤ P ⊔ W from le_sup_left) hv
    have u (j) (l : j ∈ F) : fieldLine J K v ≤ (fieldLine J K (f j))ᗮ := by
      have d : fieldLine J K (f j) ≤ W :=
        Finset.le_sup (f := fun k => fieldLine J K (f k)) l
      exact field_orthogonal s (orthogonal_le (le_trans d le_sup_right) hv)
    let y := Function.update f i v
    have e : y i = v := Function.update_self _ _ _
    have m (j) (l : j ∈ F) : y j = f j :=
      Function.update_of_ne (fun a : j = i => hi (a ▸ l)) _ _
    refine ⟨y,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h'
      · rw [e]; exact ⟨p,n⟩
      rw [m j h']; exact h j h'
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
    · exact (ne rfl).elim
    · rw [e,m k hk']; exact u k hk'
    · rw [m j hj',e]; exact perp_symmetry (u j hj')
    rw [m j hj',m k hk']
    exact g j hj' k hk' ne

structure LinePair (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (x y : E) : Prop where
  left : ‖x‖ = 1
  right : ‖y‖ = 1
  first : fieldLine J K x ≤ Qᗮ
  second : fieldLine J K y ≤ Qᗮ
  apart : fieldLine J K x ≤ (fieldLine J K y)ᗮ

theorem LinePair.move (a : LinePair J K Q x y) (s : ScalarList J K)
    {w : E} (b : LinePair J K Q z w)
    (zx : fieldLine J K z ≤ (fieldLine J K x)ᗮ)
    (zy : fieldLine J K z ≤ (fieldLine J K y)ᗮ)
    (wy : fieldLine J K w ≤ (fieldLine J K y)ᗮ) :
    ∃ V, Admissible Q J K V ∧ V x = z ∧ V y = w := by
  have u := field_sign s (field_sub a.first b.first)
  have v := field_sign s (field_sub a.second b.second)
  refine ⟨_,v.product u,?_,?_⟩
  · change negateOn _ (negateOn _ x) = z
    rw [field_swap s (a.left.trans b.left.symm) (perp_symmetry zx)]
    have h := field_sub (perp_symmetry zy) (perp_symmetry b.apart)
    exact negateOn_fix (perp_symmetry h (fieldLine_self _ _ _))
  change negateOn _ (negateOn _ y) = w
  have h := field_sub a.apart zy
  rw [negateOn_fix (perp_symmetry h (fieldLine_self _ _ _)),
    field_swap s (a.right.trans b.right.symm) (perp_symmetry wy)]

end Sketch
end BGT.Gap.Power.Rotations
