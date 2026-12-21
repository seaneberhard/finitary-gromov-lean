/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandChunks

/-! Take the separated summands until the remainder has small cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Spectrum
variable {I : Type} [Fintype I] [DecidableEq I] {z : I → ℝ} {g w : ℝ}
  {m d : ℕ}

theorem Scattered.fill (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) (mp : 0 < m)
    {s : Finset I} (far : Rotations.Separated s z g) :
    ∃ c : Finset (Finset I), Selection z g m c ∧ (∀ t ∈ c, t ⊆ s) ∧
      c.card*m ≤ s.card ∧ 4*(s \ c.biUnion id).card < d+4*m := by
  by_cases many : d+4*m ≤ 4*s.card
  · obtain ⟨t,u,x,y,h⟩ := light.pack pos size far many
    have small : (s \ t).card < s.card := by
      rw [card_sdiff_of_subset u]
      have a := card_le_card u
      omega
    obtain ⟨c,b,f,i,j⟩ := Scattered.fill light pos size mp (separated_sdiff far h)
    have z (r) (v : r ∈ c) : Disjoint t r :=
      disjoint_left.mpr fun _ k l => (Finset.mem_sdiff.mp (f r v l)).2 k
    have ne : t ∉ c := by
      intro v
      have r : t = ∅ := disjoint_self.mp (z t v)
      simp [r] at x
      omega
    have rem : s \ (insert t c).biUnion id = (s \ t) \ c.biUnion id := by
      rw [Finset.biUnion_insert]
      ext a
      simp [and_assoc,not_or]
    refine ⟨insert t c,⟨?_,?_,?_⟩,?_,?_,by rw [rem];exact j⟩
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj₀
      · exact (e rfl).elim
      · exact z _ hj₀
      · exact (z _ hi₀).symm
      exact b.disjoint hi₀ hj₀ e
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨x,y⟩
      exact b.dims _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact h
      exact b.gaps _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact u
      exact (f _ hi).trans sdiff_subset
    rw [card_insert_of_notMem ne,Nat.add_mul,one_mul]
    rw [card_sdiff_of_subset u] at i
    have a := card_le_card u
    omega
  refine ⟨∅,⟨?_,by simp,by simp⟩,by simp,by simp,by simpa using (lt_of_not_ge many)⟩
  intro i hi
  simp at hi
termination_by s.card

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
