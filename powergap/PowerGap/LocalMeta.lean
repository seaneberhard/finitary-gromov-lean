/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalCentral

/-! Commutators in a short alphabet commute to high accuracy if the next set of commutators is nearly central. -/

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

theorem word_charge (sub : T ⊆ D^r) (x : X ∈ T^n) : X ∈ D^(r*n) := by
  rw [pow_mul]
  exact pow_subset_pow_left sub x

theorem bracket_charge (sym : D⁻¹ = D) (x : X ∈ D^r) (y : Y ∈ D^r) : ⁅X,Y⁆ ∈ D^(4*r) := by
  rw [commutatorElement_def,show 4*r=r+r+r+r by omega]
  exact sym_word_mul (sym_word_mul (sym_word_mul x y) (sym_word_inv sym x)) (sym_word_inv sym y)

theorem ce.meta (sym : D⁻¹ = D) (one : 1 ∈ D) (e : 1 ∈ T) (sub : T ⊆ D^r)
    (x : X ∈ T^n) (y : Y ∈ T^n) (u : U ∈ T^n) (v : V ∈ T^n)
    (fit : 25*(r*n)+8*r ≤ l)
    (small : ∀ A ∈ T, ∀ B ∈ T, ∀ W ∈ D, ∀ Z ∈ D^l, ce ⁅⁅A,B⁆,W⁆ Z ≤ η) :
    ce ⁅X,Y⁆ ⁅U,V⁆ ≤ (n:ℝ)*((n:ℝ)*(2*((↑(5*(r*n):ℕ):ℝ)*η))) := by
  apply ce.bracket_pair e x y
  intro P p A a B b
  rw [show P⁻¹*⁅U,V⁆*P = ⁅P⁻¹*U*P,P⁻¹*V*P⁆ by simp only [commutatorElement_def];group]
  have hp := word_charge sub p
  have room : r*(n+n)+r*n+r*(n+n) ≤ 5*(r*n) := by ring_nf; exact le_rfl
  apply ce.central sym one (bracket_charge sym (sub a) (sub b))
    (sym_word_pre sym one hp (word_charge sub u) room)
    (sym_word_pre sym one hp (word_charge sub v) room)
    (l := l) (by omega)
  exact small _ a _ b

end Sketch
end BGT.Gap.Power.Rotations
