/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandInside

/-! Fill a separated summand to the target size with less than twice the target rank. -/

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

variable [Fintype I]

theorem Scattered.pack (light : Scattered z w d m)
    (pos : 0 < g) (size : (Fintype.card I:ℝ)*g ≤ w)
    (far : Rotations.Separated s z g) (many : d + 4*m ≤ 4*s.card) :
    ∃ t ⊆ s, m ≤ t.card ∧ t.card ≤ 2*m ∧ Rotations.Separated t z g := by
  let B := s.powerset.filter (fun t => t.card ≤ m ∧ Rotations.Separated t z g)
  have ne : B.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,?_⟩⟩
    intro i hi
    simp at hi
  obtain ⟨t,ht,last⟩ := exists_max_image _ Finset.card ne
  obtain ⟨h,u,v⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp h
  have count : d ≤ 4*(s \ t).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨i,a,b⟩ := light _ count
  obtain ⟨r,y,p,j,k⟩ := ball_inside (separated_sdiff far v) a pos size
  have incl := union_subset sub (y.trans sdiff_subset)
  have cut := separated_union v k
  refine ⟨t ∪ r,incl,?_,(card_union_le _ _).trans ?_,cut⟩
  · by_contra! less
    have strict : t ⊂ t ∪ r :=
      ⟨subset_union_left,fun e => (mem_sdiff.mp a).2 (e (mem_union.mpr (Or.inr p)))⟩
    exact (card_lt_card strict).not_ge
      (last _ (mem_filter.mpr ⟨mem_powerset.mpr incl,less.le,cut⟩))
  have l := (card_le_card j).trans b
  omega

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
