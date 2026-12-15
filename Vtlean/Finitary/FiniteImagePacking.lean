import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.MetricSpace.Basic

/-! # A maximal separated cover of an actual finite metric image -/

namespace Vtlean.Finitary

variable {E : Type*} [MetricSpace E]

/-- A subset of maximum cardinality among the separated subsets covers the
original finite set. Strict separation gives closed-radius covering balls. -/
theorem exists_finite_separated_cover (T : Finset E) (hT : T.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ I : Finset E, I ⊆ T ∧ I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → r < dist x y) ∧
      (∀ x ∈ T, ∃ y ∈ I, dist x y ≤ r) := by
  classical
  let sep := fun I : Finset E => ∀ x ∈ I, ∀ y ∈ I, x ≠ y → r < dist x y
  let F := T.powerset.filter sep
  have hF : F.Nonempty := ⟨∅, by simp [F, sep]⟩
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image Finset.card hF
  have hsub : I ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  have hsep : sep I := (Finset.mem_filter.mp hI).2
  have hcover (x : E) (hx : x ∈ T) : ∃ y ∈ I, dist x y ≤ r := by
    by_contra h
    have hfar : ∀ y ∈ I, r < dist x y := by push Not at h; exact h
    have hxI : x ∉ I := by
      intro hm
      have hh := hfar x hm
      simp only [dist_self] at hh
      linarith
    have hs : sep (insert x I) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huI
      · rcases Finset.mem_insert.mp hv with rfl | hvI
        · exact (huv rfl).elim
        · exact hfar v hvI
      · rcases Finset.mem_insert.mp hv with rfl | hvI
        · simpa only [dist_comm] using hfar u huI
        · exact hsep u huI v hvI huv
    have hm : insert x I ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hx, hsub⟩), hs⟩
    have hc := hmax (insert x I) hm
    rw [Finset.card_insert_of_notMem hxI] at hc
    omega
  obtain ⟨x, hx⟩ := hT
  obtain ⟨y, hy, _⟩ := hcover x hx
  exact ⟨I, hsub, ⟨y, hy⟩, hsep, hcover⟩

end Vtlean.Finitary
