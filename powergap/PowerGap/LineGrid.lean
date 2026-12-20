/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ManyLines

/-! Two disjoint rows of orthogonal lines give a square array of images of a prescribed ordered pair. -/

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

variable {n : ℕ}

def GridSlots (J K : E →L[ℝ] E) (x y : E) (g : (Fin n × Fin n) → Rot E) :=
  (∀ p q, p.1 ≠ q.1 → fieldLine J K (g p x) ≤ (fieldLine J K (g q x))ᗮ) ∧
  (∀ p q, p.2 ≠ q.2 → fieldLine J K (g p y) ≤ (fieldLine J K (g q y))ᗮ) ∧
  (∀ p q, fieldLine J K (g p x) ≤ (fieldLine J K (g q y))ᗮ)

theorem LinePair.grid (a : LinePair J K Q x y) (s : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E) :
    ∃ g : (Fin n × Fin n) → Rot E, (∀ p, Admissible Q J K (g p)) ∧
      GridSlots J K x y g := by
  let S := forbidden J K Q
  let R := fieldLine J K x ⊔ fieldLine J K y
  let F := (univ : Finset (Fin n ⊕ Fin n))
  have r : finrank ℝ (S ⊔ R : Submodule ℝ E) + 4*F.card ≤ finrank ℝ E := by
    have b : finrank ℝ R ≤ 8 := (add_rank_bound _ _).trans
      (Nat.add_le_add (line_rank_le _ _ _) (line_rank_le _ _ _))
    have c : finrank ℝ S ≤ 4 * finrank ℝ Q := forbidden_rank _ _ _
    have := add_rank_bound S R
    rw [show F=univ from rfl,card_univ,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨v,h,o⟩ := many_lines s F r
  have u (i) := h i (mem_univ _)
  have free (i) : fieldLine J K (v i) ≤ Qᗮ :=
    field_free s (orthogonal_le (show S ≤ S ⊔ R from le_sup_left) (u i).1)
  have vx (i) : fieldLine J K (v i) ≤ (fieldLine J K x)ᗮ :=
    field_orthogonal s (orthogonal_le
      (show fieldLine J K x ≤ S ⊔ R from le_trans le_sup_left le_sup_right) (u i).1)
  have vy (i) : fieldLine J K (v i) ≤ (fieldLine J K y)ᗮ :=
    field_orthogonal s (orthogonal_le
      (show fieldLine J K y ≤ S ⊔ R from le_trans le_sup_right le_sup_right) (u i).1)
  have ort (i j) := o i (mem_univ _) j (mem_univ _)
  have m (p : Fin n × Fin n) : ∃ U, Admissible Q J K U ∧
      U x = v (.inl p.1) ∧ U y = v (.inr p.2) :=
    a.move s ⟨(u _).2,(u _).2,free _,free _,ort _ _ (by simp)⟩ (vx _) (vy _) (vy _)
  choose g w b c using m
  refine ⟨g,w,?_,?_,?_⟩
  · intro p q ne
    rw [b,b]; exact ort _ _ (by simpa)
  · intro p q ne
    rw [c,c]; exact ort _ _ (by simpa)
  intro p q
  rw [b,c]; exact ort _ _ (by simp)

end Sketch
end BGT.Gap.Power.Rotations
