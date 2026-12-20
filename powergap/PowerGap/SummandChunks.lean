/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandPack

/-! Select a specified number of disjoint summands with a quantitative gap on each boundary. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum
variable {I : Type} [DecidableEq I] {s t : Finset I} {z : I → ℝ} {g w : ℝ}
  {n m d q : ℕ}

structure Selection (z : I → ℝ) (g : ℝ) (m : ℕ) (c : Finset (Finset I)) : Prop where
  disjoint : (c : Set (Finset I)).PairwiseDisjoint id
  dims : ∀ t ∈ c, m ≤ t.card ∧ t.card ≤ 2*m
  gaps : ∀ t ∈ c, Rotations.Separated t z g

variable [Fintype I]

theorem Scattered.chunks (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) (mp : 0 < m)
    (far : Rotations.Separated s z g) (many : d + 8*q*m ≤ 4*s.card) :
    ∃ c : Finset (Finset I), c.card = q ∧ Selection z g m c ∧ ∀ t ∈ c, t ⊆ s := by
  induction q generalizing s with
  | zero =>
    refine ⟨∅,rfl,⟨?_,by simp,by simp⟩,by simp⟩
    intro i hi
    simp at hi
  | succ q ih =>
    rw [Nat.mul_succ,add_mul] at many
    obtain ⟨t,u,x,y,h⟩ := light.pack pos size far (by omega)
    obtain ⟨c,a,b,f⟩ := ih (separated_sdiff far h) (by rw [card_sdiff_of_subset u]; omega)
    have z (r) (v : r ∈ c) : Disjoint t r :=
      disjoint_left.mpr fun _ k l => (mem_sdiff.mp (f r v l)).2 k
    have ne : t ∉ c := by
      intro v
      have r : t = ∅ := disjoint_self.mp (z t v)
      simp [r] at x
      omega
    refine ⟨insert t c,by rw [card_insert_of_notMem ne,a],⟨?_,?_,?_⟩,?_⟩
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
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact u
    exact (f i hi).trans sdiff_subset

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
