/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceDual
public import Mathlib.Algebra.BigOperators.Fin

/-! Project in the sample index to obtain a low-purity tail with an explicit rank budget. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {A : Type} [Fintype A] {U V : A → Table I} {k l : ℕ}

structure Factors (U V : A → Table I) (l : ℕ) where
  q : Fin l → A → ℝ
  M : Fin l → Table I
  unit : ∀ i, ∑ x, (q i x)^2 = 1
  recovers : ∀ x, U x = V x + ∑ i, q i x • M i
  split : trace (rowGram U) = trace (rowGram V) + ∑ i, pair (M i) (M i)
  weaker : Weaker V U

def Factors.empty (U : A → Table I) : Factors U U 0 where
  q := Fin.elim0
  M := Fin.elim0
  unit := fun i => Fin.elim0 i
  recovers := by simp
  split := by simp
  weaker := Weaker.refl _

def Factors.extend (q : A → ℝ) (unit : ∑ x, q x ^2 = 1)
    (h : Factors (eraseDir U q) V l) : Factors U V (l+1) where
  q := Fin.cons q h.q
  M := Fin.cons (mixture U q) h.M
  unit := by
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using unit
    | succ j => simpa only [Fin.cons_succ] using h.unit j
  recovers := by
    intro x
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have y := h.recovers x
    rw [eraseDir,sub_eq_iff_eq_add] at y
    rw [y]
    ac_rfl
  split := by
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← trace_drop U q unit, h.split]
    ring
  weaker := h.weaker.trans (erase_weaker U q unit)

theorem Factors.trace_le (h : Factors U V l) : trace (rowGram V) ≤ trace (rowGram U) := by
  rw [h.split]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => pair_nonneg _)

theorem Factors.price (h : Factors U V l) :
    ∑ i, pair (h.M i) (h.M i) ≤ trace (rowGram U) := by
  rw [h.split]
  exact le_add_of_nonneg_left (trace_nonneg _)

/-- The tail after removing at most k directions. -/
theorem peel (U : A → Table I) (ha : 0 ≤ a) (budget : trace (rowGram U) ≤ k*a) :
    ∃ l ≤ k, ∃ V : A → Table I, Nonempty (Factors U V l) ∧
      purity V ≤ a * trace (rowGram V) := by
  induction k using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    by_cases h : purity U ≤ a * trace (rowGram U)
    · exact ⟨0, Nat.zero_le _, U, ⟨Factors.empty _⟩, h⟩
    obtain ⟨q,unit,d⟩ := high_direction U ha (lt_of_not_ge h)
    have e := trace_drop U q unit
    have pos : k ≠ 0 := by
      intro eq
      rw [eq, Nat.cast_zero, zero_mul] at budget
      linarith only [budget,e,d,ha,trace_nonneg (eraseDir U q)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
    rw [Nat.cast_succ] at budget
    have left : trace (rowGram (eraseDir U q)) ≤ k*a := by
      linarith only [budget,e,d]
    obtain ⟨l,hl,V,⟨p⟩,endBound⟩ := ih k (Nat.lt_succ_self k) _ left
    exact ⟨l+1,Nat.succ_le_succ hl,V,⟨p.extend q unit⟩,endBound⟩

end Growth.Sieve
