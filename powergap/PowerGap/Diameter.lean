/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Polar

/-! Covering by sets of bounded diameter. In a direct sum the diameters are combined using the maximum of the two summand bounds. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {I E F H : Type} [Finite I] [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedAddCommGroup H]
  {s t : Finset I} {ρ σ : ℝ} {A : I → E}

def cells (s : Finset I) (A : I → E) (ρ : ℝ) (N : ℕ) : Prop :=
  ∃ f : I → ℕ, (s.image f).card ≤ N ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = f j → ‖A i - A j‖ ≤ ρ

theorem number_labels (I : Type) [Finite I] : ∃ f : I → ℕ, Function.Injective f := by
  let := Fintype.ofFinite I
  exact ⟨fun x => (Fintype.equivFin I x).val,
    fun _ _ eq => (Fintype.equivFin I).injective (Fin.ext eq)⟩

theorem cell_witness (s : Finset I) (A : I → E) (ρ : ℝ) :
    ∃ N : ℕ, cells s A ρ N := by
  obtain ⟨f,hf⟩ := number_labels I
  exact ⟨s.card,f,card_image_le,fun _ _ _ _ ne eq => (ne (hf eq)).elim⟩

open Classical in
def cost (s : Finset I) (A : I → E) (ρ : ℝ) : ℕ :=
  Nat.find (cell_witness s A ρ)

theorem realization (s : Finset I) (A : I → E) (ρ : ℝ) :
    cells s A ρ (cost s A ρ) := by
  classical
  exact Nat.find_spec (cell_witness s A ρ)

theorem cells.bound {N : ℕ} (h : cells s A ρ N) : cost s A ρ ≤ N := by
  classical
  exact Nat.find_min' (cell_witness s A ρ) h

theorem cost_le_card (s : Finset I) (A : I → E) (ρ : ℝ) : cost s A ρ ≤ s.card := by
  obtain ⟨f,hf⟩ := number_labels I
  exact cells.bound ⟨f,card_image_le,fun _ _ _ _ ne eq => (ne (hf eq)).elim⟩

theorem card_le_cost (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < ‖A i - A j‖) :
    s.card ≤ cost s A ρ := by
  obtain ⟨f,num,col⟩ := realization s A ρ
  suffices h : Set.InjOn f (s:Set I) by rwa [card_image_of_injOn h] at num
  intro i hi j hj eq
  by_contra ne
  exact (sep i hi j hj ne).not_ge (col i hi j hj ne eq)

omit [Finite I] in
theorem close_in_cell (pos : 0 ≤ ρ) {f : I → ℕ}
    (col : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = f j → ‖A i - A j‖ ≤ ρ)
    (i) (hi : i ∈ s) (j) (hj : j ∈ s) (eq : f i = f j) : ‖A i - A j‖ ≤ ρ := by
  rcases eq_or_ne i j with rfl | ne
  · simpa only [sub_self,norm_zero] using pos
  exact col i hi j hj ne eq

theorem joint_cost (s : Finset I) (A : I → E) (B : I → F) (C : I → H)
    (merge : ∀ i ∈ s, ∀ j ∈ s, ‖B i - B j‖ ≤ σ → ‖C i - C j‖ ≤ σ → ‖A i - A j‖ ≤ ρ) :
    cost s A ρ ≤ cost s B σ * cost s C σ := by
  obtain ⟨f,hf,cf⟩ := realization s B σ
  obtain ⟨g,hg,cg⟩ := realization s C σ
  refine cells.bound ⟨fun i => Nat.pair (f i) (g i),?_,?_⟩
  · refine le_trans (card_le_card (t := ((s.image f) ×ˢ (s.image g)).image Nat.pairEquiv) ?_)
      (card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul hf hg)))
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(f i,g i),mem_product.mpr
      ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩,rfl⟩
  intro i hi j hj ne eq
  obtain ⟨e1,e2⟩ := Nat.pair_eq_pair.mp eq
  exact merge _ hi _ hj (cf i hi j hj ne e1) (cg i hi j hj ne e2)

end BGT.Gap.Power.Rotations
