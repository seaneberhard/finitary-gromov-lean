/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RealTrace

/-! A least positive order with a cutoff, for a local predicate closed under subtraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {M L : ℕ} {A : ℕ → Prop}

def orderSet (A : ℕ → Prop) (M : ℕ) : Finset ℕ :=
  insert M ((Icc 1 M).filter A)

def clipped (A : ℕ → Prop) (M : ℕ) : ℕ :=
  (orderSet A M).min' ⟨M,mem_insert_self _ _⟩

theorem clipped_mem : clipped A M = M ∨ (0 < clipped A M ∧ clipped A M ≤ M) ∧ A (clipped A M) := by
  have h : clipped A M ∈ orderSet A M := min'_mem _ _
  simpa [orderSet, Nat.succ_le_iff] using h

theorem clipped_pos (A : ℕ → Prop) (h : 0 < M) : 0 < clipped A M := by
  rcases (clipped_mem (A := A) (M := M)) with x|x
  · exact h.trans_eq x.symm
  exact x.1.1

theorem clipped_le (A : ℕ → Prop) (M : ℕ) : clipped A M ≤ M :=
  min'_le _ _ (mem_insert_self _ _)

theorem clipped_min {k : ℕ} (pos : 0 < k) (high : A k) :
    clipped A M ≤ k := by
  rcases le_total M k with l|l
  · exact (clipped_le A _).trans l
  exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,l⟩,high⟩))

theorem clipped_dvd (mp : 0 < M) (step : ∀ i ≤ M, ∀ j < i, A i → A j → A (i-j))
    {k : ℕ} (kp : 0 < k) (km : k ≤ M) (hk : A k) :
    clipped A M ∣ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have le : clipped A M ≤ k := clipped_min kp hk
    rcases le.eq_or_lt with e|l
    · exact dvd_of_eq e
    have p : 0 < clipped A M := clipped_pos A mp
    have h : A (clipped A M) :=
      (clipped_mem.resolve_left (show clipped A M ≠ M by omega)).2
    have a := ih (k-clipped A M) (by omega) (by omega) (by omega) (step k km _ l hk h)
    have g := dvd_add a (dvd_refl _)
    rwa [Nat.sub_add_cancel le] at g

theorem clipped_orders (mp : 0 < M)
    (step : ∀ i ≤ M*M, ∀ j < i, A i → A j → A (i-j)) :
    ∃ q, 0 < q ∧ clipped A M ≤ q ∧
      ∀ j < M, q ∣ (j+1)*clipped (fun i => A ((j+1)*i)) M ∨
        clipped (fun i => A ((j+1)*i)) M = M := by
  have a := Nat.mul_pos mp mp
  refine ⟨clipped A (M*M),clipped_pos A a,?_,?_⟩
  · rcases (clipped_mem (M := M*M) (A := A)) with h|h
    · rw [h]
      exact (clipped_le A M).trans (Nat.le_mul_of_pos_right _ mp)
    exact clipped_min h.1.1 h.2
  intro j hj
  rcases (clipped_mem (M := M) (A := fun i => A ((j+1)*i))) with h|h
  · exact Or.inr h
  exact Or.inl (clipped_dvd a step (by exact Nat.mul_pos (Nat.succ_pos _) h.1.1)
    (Nat.mul_le_mul hj h.1.2) h.2)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
