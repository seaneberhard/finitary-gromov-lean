/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ManyLines

/-! Select a pair imposing line orthogonality also after applying the second rotation. -/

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
variable {P Q : Submodule ℝ E}

theorem triple_perp (s : ScalarList J K) (R S : Rot E) (P : Submodule ℝ E)
    (d : 12*finrank ℝ P < finrank ℝ E) :
    ∃ p : E, ‖p‖ = 1 ∧ fieldLine J K p ≤ Pᗮ ∧
      fieldLine J K (R p) ≤ Pᗮ ∧ fieldLine J K (S p) ≤ Pᗮ := by
  let F := forbidden J K P
  let G (V : Rot E) := F.map (adjoint (op V)).toLinearMap
  let H := F ⊔ (G R ⊔ G S)
  have r : finrank ℝ F ≤ 4*finrank ℝ P := forbidden_rank _ _ _
  have g (V : Rot E) : finrank ℝ (G V) ≤ finrank ℝ F := finrank_map_le _ _
  have a : finrank ℝ H < finrank ℝ E := by
    have c := add_rank_bound F (G R ⊔ G S)
    have e := add_rank_bound (G R) (G S)
    have m := g R
    have n := g S
    unfold H
    omega
  obtain ⟨p,f,u⟩ := perp_unit a
  have h (V : Rot E) (v : G V ≤ H) : V p ∈ Fᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro y hy
    have i : adjoint (op V) y ∈ G V := ⟨y,hy,rfl⟩
    have l := (mem_orthogonal _ _).mp f _ (v i)
    rw [adjoint_inner_left] at l
    exact l
  exact ⟨p,u,field_free s (orthogonal_le (show F ≤ H from le_sup_left) f),
    field_free s (h R (le_trans le_sup_left le_sup_right)),
    field_free s (h S (le_trans le_sup_right le_sup_right))⟩

theorem pair_perp (s : ScalarList J K) (R S : Rot E) (P : Submodule ℝ E)
    (i : Q ≤ P) (d : 12*(finrank ℝ P + 8) < finrank ℝ E) :
    ∃ p w : E, LinePair J K Q p w ∧ fieldLine J K (R p) ≤ Pᗮ ∧
      fieldLine J K (S w) ≤ Pᗮ ∧ fieldLine J K (S p) ≤ Pᗮ ∧
      fieldLine J K (S w) ≤ (fieldLine J K (S p))ᗮ := by
  obtain ⟨p,u,a,b,c⟩ := triple_perp s R S P (by omega)
  let A := fieldLine J K p
  let B := fieldLine J K (S p)
  let T := P ⊔ (A ⊔ B)
  have h : 12*finrank ℝ T < finrank ℝ E := by
    have j : finrank ℝ A ≤ 4 := line_rank_le _ _ _
    have k : finrank ℝ B ≤ 4 := line_rank_le _ _ _
    have l := add_rank_bound A B
    have m := add_rank_bound P (A ⊔ B)
    unfold T
    omega
  obtain ⟨w,v,e,_,f⟩ := triple_perp s R S T h
  have j := orthogonal_le (show P ≤ T from le_sup_left)
  have k := orthogonal_le (show A ≤ T from le_trans le_sup_left le_sup_right)
  have l := orthogonal_le (show B ≤ T from le_trans le_sup_right le_sup_right)
  exact ⟨p,w,⟨u,v,a.trans (orthogonal_le i),e.trans (j.trans (orthogonal_le i)),
    perp_symmetry (e.trans k)⟩,b,f.trans j,c,f.trans l⟩

def lineGuard (Q L : Submodule ℝ E) (M : E →L[ℝ] E) :=
  (Q ⊔ L) ⊔ (L.map M.toLinearMap ⊔ L.map (adjoint M).toLinearMap)

theorem guard_rank (Q L : Submodule ℝ E) (M : E →L[ℝ] E) :
    finrank ℝ (lineGuard Q L M) ≤ finrank ℝ Q + 3*finrank ℝ L := by
  refine (add_rank_bound _ _).trans ?_
  refine (Nat.add_le_add (add_rank_bound _ _) (add_rank_bound _ _)).trans ?_
  refine (Nat.add_le_add le_rfl
    (Nat.add_le_add (finrank_map_le _ _) (finrank_map_le _ _))).trans ?_
  omega

end Sketch
end BGT.Gap.Power.Rotations
