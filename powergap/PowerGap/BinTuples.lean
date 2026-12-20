/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BinStability
public import PowerGap.UniversalTuples

/-! The sampling bound only pays for the bins of a list and one exceptional set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {M N t : ℕ}

def TestsAt (M : ℕ) (p : Fin (8*N) → Fin (width t) → B) : Prop :=
  ∀ (s : Finset B) (z : B → ℂ), 16 * width t * s.card ≤ Fintype.card B →
    (∀ i, ‖z i‖ = 1) → ∃ l : Fin M × Bool → Finset B,
      (∀ j : Fin M, ‖∑ i, (z i)^(j.val+1)‖ ≤ Fintype.card B / (100:ℝ) →
        ∀ i ∈ l (j,true), ∀ k ∈ l (j,false), 1/4 ≤ ‖(z i)^(j.val+1)-(z k)^(j.val+1)‖) ∧
      ∃ U : Finset (Fin (8*N)), 4*N ≤ U.card ∧
        ∀ v ∈ U, (∀ i, p v i ∉ s) ∧ ∀ j, ∃ i, p v i ∈ l j

theorem bin_tuples [Nonempty B] (big : 6000001 ≤ t)
    (cap : Fintype.card (Fin M × Bool) ≤ t^1100462)
    (size : Fintype.card (Finset B × (B → Stamp M)) ≤ 2^N) :
    ∃ p : Fin (8*N) → Fin (width t) → B, TestsAt M p := by
  let C := Finset B × (B → Stamp M)
  choose a g f using fun (q : B → Stamp M) (j : Fin M) => stamp_sets q j
  let l := fun (q : B → Stamp M) (v : Fin M × Bool) => a q v.1 v.2
  let ok (c : C) := 16 * width t * c.1.card ≤ Fintype.card B
  let bad (c : C) : Finset (Fin (width t) → B) :=
    if ok c then tests (width t) c.1 (l c.2) else ∅
  have rate (c : C) : 8 * (bad c).card ≤ Fintype.card (Fin (width t) → B) := by
    by_cases h : ok c
    · rw [show bad c = _ from ite_eq_left h]
      exact tests_small c.1 (l c.2) (Nat.mul_pos (by decide) (pow_pos (by omega) _))
        h (fun i => sampling_rate big (g c.2 i.1 i.2) cap)
    simp [bad,h]
  obtain ⟨p,hp⟩ := simultaneous bad rate size
  refine ⟨p,?_⟩
  intro s z tiny unit
  let c : C := (s,phaseStamp M z unit)
  have lo := hp c
  let U := (univ.filter fun i => p i ∈ bad c)ᶜ
  refine ⟨l c.2,fun j => f c.2 j z unit rfl,U,by unfold U; rw [card_compl,Fintype.card_fin]; omega,?_⟩
  intro v hv
  have h : p v ∉ bad c := fun e => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [show bad c = tests (width t) s (l c.2) from ite_eq_left (show ok c from tiny)] at h
  exact ⟨fun i hi => h (mem_union.mpr (Or.inl (visits i hi))),
    fun j => does_hit fun e => h (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)))⟩

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
