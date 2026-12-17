/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Weighted

/-! A variational inequality for maximum weight separated subsets. Compare upper level sets after a partial isometry. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {I : Type} {s t u : Finset I} {ρ : ℝ} {d : I → I → ℝ} {w : I → ℝ}

def Apart (s : Finset I) (d : I → I → ℝ) (ρ : ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < d i j

structure Optimal (s u : Finset I) (d : I → I → ℝ) (ρ : ℝ) (w : I → ℝ) : Prop where
  sub : s ⊆ u
  far : Apart s d ρ
  best : ∀ v ⊆ u, Apart v d ρ → ∑ i ∈ v, w i ≤ ∑ i ∈ s, w i

theorem optimal_exists (u : Finset I) (d : I → I → ℝ) (ρ : ℝ) (w : I → ℝ) :
    ∃ s, Optimal s u d ρ w := by
  classical
  have ne : (u.powerset.filter fun s => Apart s d ρ).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Apart]⟩⟩
  obtain ⟨s,h,maximal⟩ := exists_max_image _ (fun s => ∑ i ∈ s, w i) ne
  obtain ⟨sub,far⟩ := mem_filter.mp h
  exact ⟨s,mem_powerset.mp sub,far,fun v vu e => maximal _ (mem_filter.mpr ⟨mem_powerset.mpr vu,e⟩)⟩

theorem Apart.mono (h : Apart s d ρ) (sub : t ⊆ s) : Apart t d ρ :=
  fun i hi j hj => h i (sub hi) j (sub hj)

theorem Apart.join [DecidableEq I] (h : Apart s d ρ) (k : Apart t d ρ)
    (symm : ∀ i j, d i j = d j i) (cross : ∀ i ∈ s, ∀ j ∈ t, ρ < d i j) :
    Apart (s ∪ t) d ρ := by
  intro i hi j hj ne
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
  · exact h _ a _ b ne
  · exact cross _ a _ b
  · rw [symm]; exact cross _ b _ a
  · exact k _ a _ b ne

theorem Optimal.replace [DecidableEq I] (h : Optimal s u d ρ w) (sub : t ⊆ s)
    {v : Finset I} (inside : v ⊆ u) (far : Apart v d ρ)
    (symm : ∀ i j, d i j = d j i) (self : ∀ i, d i i ≤ ρ)
    (cross : ∀ i ∈ v, ∀ j ∈ s, j ∉ t → ρ < d i j) :
    ∑ i ∈ v, w i ≤ ∑ i ∈ t, w i := by
  have sep (i) (hi : i ∈ v) (j) (hj : j ∈ s \ t) : ρ < d i j :=
    cross _ hi _ (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  have dis : Disjoint v (s \ t) :=
    disjoint_left.mpr fun i hi hj => (self i).not_gt (sep i hi i hj)
  have a := h.best _ (union_subset inside (sdiff_subset.trans h.sub))
    (far.join (h.far.mono sdiff_subset) symm sep)
  rw [sum_union dis] at a
  have e := sum_sdiff sub (f := w)
  linarith

theorem Optimal.test (h : Optimal s u d ρ w) (sub : t ⊆ s)
    (symm : ∀ i j, d i j = d j i) (self : ∀ i, d i i ≤ ρ) (wp : ∀ i ∈ u, 0 ≤ w i)
    (T : I → I) (inj : Function.Injective T) (moves : ∀ i ∈ t, T i ∈ u)
    (isom : ∀ i j, d (T i) (T j) = d i j)
    {F G : I → ℝ} (fp : ∀ i ∈ t, 0 ≤ F i) (gp : ∀ i ∈ s, 0 ≤ G i)
    (compare : ∀ i ∈ t, ∀ j ∈ s, d (T i) j ≤ ρ → F i ≤ G j) :
    ∑ i ∈ t, w (T i) * F i ≤ ∑ j ∈ s, w j * G j := by
  classical
  apply weighted_layers (m := fun i => w (T i)) (fun _ hi => wp _ (moves _ hi))
    (fun _ hi => wp _ (h.sub hi)) fp gp
  intro c _
  let r := t.filter fun i => c ≤ F i
  have inside : r.image T ⊆ u := image_subset_iff.mpr fun _ hi =>
    moves _ (mem_filter.mp hi).1
  have far : Apart (r.image T) d ρ := by
    intro i hi j hj ne
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
    rw [isom]
    exact h.far _ (sub (mem_filter.mp hi').1) _ (sub (mem_filter.mp hj').1)
      (fun eq => ne (congrArg T eq))
  have e := h.replace (filter_subset (fun j => c ≤ G j) s) inside far symm self (by
    intro i hi j hj no
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨mem,le⟩ := mem_filter.mp hk
    exact lt_of_not_ge fun l => no (mem_filter.mpr ⟨hj,le.trans (compare k mem j hj l)⟩))
  rw [sum_image (fun _ _ _ _ eq => inj eq)] at e
  exact e

end BGT.Gap.Power.Rotations
