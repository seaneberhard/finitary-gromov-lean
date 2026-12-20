/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalBrackets

/-! A bound on individual conjugated commutators extends linearly to a word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


theorem ce.swap (X Y Z : Rot E) : ce ⁅Y,X⁆ Z = ce ⁅X,Y⁆ Z := by
  rw [show ⁅Y,X⁆ = ⁅X,Y⁆⁻¹ by simp only [commutatorElement_def]; group,ce.inv]

theorem ce.bracket_word {K : Finset (Rot E)} [DecidableEq (Rot E)] (one : 1 ∈ K)
    (h : U ∈ K^n) (b : ∀ P ∈ K^n, ∀ W ∈ K, ce ⁅W,V⁆ (P⁻¹*Z*P) ≤ η) :
    ce ⁅U,V⁆ Z ≤ (n:ℝ)*η := by
  induction n generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at h
    simp [h,ce,ud,commutatorElement_def]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨P,p,W,w,rfl⟩ := mem_mul.mp h
    have sub := pow_subset_pow_right one (Nat.le_succ n)
    refine (ce.bracket_mul _ _ _ _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih p (fun A a => b A (sub a))) (b P (sub p) W w)

theorem ce.bracket_pair {K : Finset (Rot E)} [DecidableEq (Rot E)] (one : 1 ∈ K)
    (x : X ∈ K^n) (y : Y ∈ K^n)
    (b : ∀ P ∈ K^(n+n), ∀ U ∈ K, ∀ V ∈ K, ce ⁅U,V⁆ (P⁻¹*Z*P) ≤ η) :
    ce ⁅X,Y⁆ Z ≤ (n:ℝ)*((n:ℝ)*η) := by
  apply ce.bracket_word one x
  intro P p U u
  rw [ce.swap]
  apply ce.bracket_word one y
  intro Q q V v
  rw [ce.swap,show Q⁻¹*(P⁻¹*Z*P)*Q = (P*Q)⁻¹*Z*(P*Q) by group]
  exact b _ (by rw [pow_add];exact mul_mem_mul p q) U u V v

end Sketch
end BGT.Gap.Power.Rotations
