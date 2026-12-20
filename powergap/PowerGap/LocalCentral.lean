/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalExpand

/-! Passing from central commutators with letters to commutation with brackets of words. -/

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

variable [DecidableEq (Rot E)] {D T : Finset (Rot E)}

theorem sym_word_inv (sym : D⁻¹ = D) (x : X ∈ D^n) : X⁻¹ ∈ D^n := by
  have h : X⁻¹ ∈ (D^n)⁻¹ := mem_inv.mpr ⟨X,x,rfl⟩
  rwa [← inv_pow,sym] at h

theorem sym_word_mul (x : X ∈ D^n) (y : Y ∈ D^m) : X*Y ∈ D^(n+m) := by
  rw [pow_add]
  exact mul_mem_mul x y

theorem sym_word_conj (sym : D⁻¹ = D) (one : 1 ∈ D) (x : X ∈ D^n) (y : Y ∈ D^m)
    (le : n+m+n ≤ l) : X*Y*X⁻¹ ∈ D^l :=
  pow_subset_pow_right one le (sym_word_mul (sym_word_mul x y) (sym_word_inv sym x))

theorem sym_word_pre (sym : D⁻¹ = D) (one : 1 ∈ D) (x : X ∈ D^n) (y : Y ∈ D^m)
    (le : n+m+n ≤ l) : X⁻¹*Y*X ∈ D^l := by
  simpa only [inv_inv] using sym_word_conj sym one (sym_word_inv sym x) y le

theorem ce.central (sym : D⁻¹ = D) (one : 1 ∈ D)
    (w : W ∈ D^r) (x : X ∈ D^m) (y : Y ∈ D^m)
    (fit : 5*m+2*r ≤ l)
    (small : ∀ U ∈ D, ∀ V ∈ D^l, ce ⁅W,U⁆ V ≤ η) :
    ce W ⁅X,Y⁆ ≤ 2*((m:ℝ)*η) := by
  rw [two_mul]
  refine (ce.nested W X Y).trans (add_le_add ?_ ?_)
  · rw [ce.swap]
    apply ce.bracket_word one x
    intro P p U u
    rw [ce.swap]
    exact small _ u _ (sym_word_pre sym one p (sym_word_conj sym one x
      (sym_word_conj sym one w y le_rfl) le_rfl) (by omega))
  rw [ce.swap]
  apply ce.bracket_word one y
  intro P p U u
  rw [ce.swap]
  exact small _ u _ (sym_word_pre sym one p (sym_word_conj sym one y x le_rfl) (by omega))

end Sketch
end BGT.Gap.Power.Rotations
