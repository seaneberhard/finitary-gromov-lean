/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhaseMetric
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-! Packing representatives, a large cell, and translation of separated families. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

variable {D : Gauge G}

def Apart (D : Gauge G) (η : ℝ) (U : Finset G) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → η < D.d x y

theorem Apart.sub (v : Apart D η U) (s : V ⊆ U) : Apart D η V :=
  fun x hx y hy => v x (s hx) y (s hy)

/-- A largest separated family also gives a cover at the same radius. -/
theorem packing (D : Gauge G) (η : ℝ) (hp : 0 ≤ η) (S : Finset G) :
    ∃ T ⊆ S, Apart D η T ∧ ∀ x ∈ S, ∃ y ∈ T, D.d x y ≤ η := by
  classical
  let F := S.powerset.filter (Apart D η)
  have n : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp [Apart]
  obtain ⟨T,t,large⟩ := exists_max_image F Finset.card n
  obtain ⟨st,a⟩ := mem_filter.mp t
  have ts := mem_powerset.mp st
  refine ⟨T,ts,a,?_⟩
  intro x hx
  by_contra! h
  have miss : x ∉ T := fun m => (not_lt_of_ge hp) (by simpa only [D.self] using h x m)
  have u : Apart D η (insert x T) := by
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|y' <;> rcases mem_insert.mp hz with rfl|z'
    · exact False.elim (ne rfl)
    · exact h _ z'
    · rw [D.symm]; exact h _ y'
    · exact a _ y' _ z' ne
  have too := large _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx ts),u⟩)
  rw [card_insert_of_notMem miss] at too
  omega

omit [Group G] in
theorem shared {I : Type} [Fintype I] (P : G → I → Prop)
    (full : ∀ x ∈ V, ∃ i, P x i) (hv : 0 < V.card)
    (hr : 0 < k) (hi : k*Fintype.card I ≤ V.card) :
    ∃ Z ⊆ V, k ≤ Z.card ∧ ∃ i, ∀ x ∈ Z, P x i := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp hv
  obtain ⟨i,_⟩ := full x hx
  let _ : Nonempty I := ⟨i⟩
  choose! f hf using full
  have u : (k-1)*Fintype.card I < V.card :=
    (Nat.mul_lt_mul_of_pos_right (by omega) Fintype.card_pos).trans_le hi
  by_contra! h
  have b : V.card ≤ (k-1)*(univ : Finset I).card := by
    apply card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _)
    intro j _
    by_contra! v
    obtain ⟨y,hy,bad⟩ := h (V.filter fun x => f x = j) (filter_subset _ _) (by omega) j
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact bad (e ▸ hf y hy)
  rw [card_univ] at b
  exact (not_le_of_gt u) b

theorem translate (v : Apart D η V) (hs : Reach A h V) (hv : 0 < V.card) :
    ∃ W : Finset G, Reach A (h+1) W ∧ Apart D η W ∧ W.card = V.card ∧
      ∀ z ∈ W, ∃ x ∈ V, ∃ y ∈ V, z = x⁻¹*y := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp hv
  let W := V.image fun y => x⁻¹*y
  refine ⟨W,?_,?_,card_image_of_injective _ (fun _ _ e => mul_left_cancel e),?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (hs x hx).diff (hs y hy)
  · intro u hu w hw ne
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    rw [D.left]
    exact v y hy z hz (fun e => ne (by rw [e]))
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨x,hx,y,hy,rfl⟩

end Phases
end Growth.Sieve
