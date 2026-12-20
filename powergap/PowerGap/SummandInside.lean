/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandScattered
public import PowerGap.Threshold

/-! Spectral gaps are stable under unions and differences. Close to each index there is a separated set. -/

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

theorem separated_union (a : Rotations.Separated s z g) (b : Rotations.Separated t z g) :
    Rotations.Separated (s ∪ t) z g := by
  intro i hi j hj
  rcases mem_union.mp hi with u|v
  · exact a i u j (fun h => hj (mem_union.mpr (Or.inl h)))
  exact b i v j (fun h => hj (mem_union.mpr (Or.inr h)))

theorem separated_sdiff (a : Rotations.Separated s z g) (b : Rotations.Separated t z g) :
    Rotations.Separated (s \ t) z g := by
  intro i hi j hj
  obtain ⟨u,v⟩ := mem_sdiff.mp hi
  by_cases r : j ∈ s
  · rw [abs_sub_comm]
    exact b j (Classical.byContradiction fun x => hj (mem_sdiff.mpr ⟨r,x⟩)) i v
  exact a i u j r

variable [Fintype I]

theorem ball_inside (a : Rotations.Separated s z g) {i : I} (hi : i ∈ s)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w) :
    ∃ t ⊆ s, i ∈ t ∧ t ⊆ around z w i ∧ Rotations.Separated t z g := by
  obtain ⟨h,p,q,x⟩ := empty_bin (fun j => |z i-z j|) pos
  let t := s.filter (fun j => |z i-z j| ≤ h)
  refine ⟨t,filter_subset _ _,mem_filter.mpr ⟨hi,by simpa using p⟩,?_,?_⟩
  · intro j u
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2.trans (q.trans size)⟩
  intro j u k v
  obtain ⟨b,c⟩ := mem_filter.mp u
  by_cases d : k ∈ s
  · have l := (x k).resolve_left (fun y => v (mem_filter.mpr ⟨d,y⟩))
    have o := abs_add_le (z i-z j) (z j-z k)
    rw [sub_add_sub_cancel] at o
    linarith only [c,l,o]
  exact a j b k d

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
