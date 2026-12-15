import Vtlean.Finitary.BinaryWordGrowth
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! # A proved ping-pong source of binary-word injectivity -/

namespace Vtlean.Finitary

variable {G X : Type*} [Group G] [MulAction G X]

/-- Every positive binary product preserves the common ping-pong domain. -/
theorem binaryWord_smul_mem {a b : G} {D : Set X}
    (ha : ∀ x ∈ D, a • x ∈ D) (hb : ∀ x ∈ D, b • x ∈ D)
    (n : ℕ) (ε : Fin n → Bool) {x : X} (hx : x ∈ D) :
    binaryWord a b n ε • x ∈ D := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
      rw [binaryWord_succ, mul_smul]
      split
      · exact hb _ (ih _)
      · exact ha _ (ih _)

/-- Disjoint images of a common nonempty invariant domain distinguish all
fixed-length positive words. No free-semigroup conclusion is assumed. -/
theorem binaryWordsInjective_of_pingPong {a b : G} {D : Set X}
    (hD : D.Nonempty) (ha : ∀ x ∈ D, a • x ∈ D) (hb : ∀ x ∈ D, b • x ∈ D)
    (hsep : ∀ x ∈ D, ∀ y ∈ D, a • x ≠ b • y) :
    BinaryWordsInjective a b := by
  obtain ⟨x, hx⟩ := hD
  intro n
  induction n with
  | zero => intro ε δ _; exact Subsingleton.elim _ _
  | succ n ih =>
      intro ε δ heq
      have hε := binaryWord_smul_mem ha hb n (fun i => ε i.succ) hx
      have hδ := binaryWord_smul_mem ha hb n (fun i => δ i.succ) hx
      have haction := congrArg (fun g : G => g • x) heq
      rw [binaryWord_succ, binaryWord_succ, mul_smul, mul_smul] at haction
      have hhead : ε 0 = δ 0 := by
        cases he : ε 0 <;> cases hd : δ 0
        · rfl
        · exact False.elim (hsep _ hε _ hδ (by simpa [he, hd] using haction))
        · exact False.elim (hsep _ hδ _ hε (by simpa [he, hd] using haction.symm))
        · rfl
      rw [binaryWord_succ, binaryWord_succ, hhead] at heq
      have htail := ih (mul_left_cancel heq)
      funext i
      refine Fin.cases hhead (fun j => congrFun htail j) i

/-- A concrete contracting affine pair has disjoint images of `[0,1]`.
The affine action equations and the expansion factor are explicit inputs. -/
theorem binaryWordsInjective_of_real_affine_contractions
    [MulAction G ℝ] {a b : G} {q : ℝ} (hq : 2 < q)
    (ha : ∀ x : ℝ, a • x = x / q)
    (hb : ∀ x : ℝ, b • x = (x + q - 1) / q) :
    BinaryWordsInjective a b := by
  have hpos : 0 < q := by linarith
  apply binaryWordsInjective_of_pingPong (D := Set.Icc (0 : ℝ) 1)
  · exact ⟨0, by simp⟩
  · intro x hx
    rw [ha]
    exact ⟨div_nonneg hx.1 hpos.le, (div_le_iff₀ hpos).mpr (by linarith [hx.2])⟩
  · intro x hx
    rw [hb]
    exact ⟨div_nonneg (by linarith [hx.1]) hpos.le,
      (div_le_iff₀ hpos).mpr (by linarith [hx.2])⟩
  · intro x hx y hy heq
    rw [ha, hb] at heq
    have hxy := (div_left_inj' hpos.ne').mp heq
    linarith [hx.2, hy.1]

end Vtlean.Finitary
