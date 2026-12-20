/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChoice
public import PowerGap.LocalMeta

/-! A single cell of commutator records controls commutation of every difference with the whole test alphabet. -/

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

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}

def Detects (P D : Finset (Rot E)) (ε δ : ℝ) : Prop :=
  ∀ U : Rot E, (∀ W ∈ P, ce W U ≤ ε) → ∀ W ∈ D, ce W U ≤ δ

def ProbeCost (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (Rot E)] (m j : ℕ) (ε δ : ℝ) : Prop :=
  ∀ D : Finset (Rot E), 1 ∈ D → ∃ P ⊆ D^m, P.card ≤ j ∧ Detects P D ε δ

def AbelCost (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η ρ : ℝ) (N : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}, s.Nonempty →
    NearComm s R η → ∃ b, Shrink s b N ∧ Tight b R ρ

theorem ud.probe (U V W : Rot E) : ud ⁅U,W⁆ ⁅V,W⁆ = ce W (U⁻¹*V) := by
  rw [← ud.left U⁻¹,← ud.right (W*V),ce]
  congr 1 <;> simp only [commutatorElement_def] <;> group

theorem ud.orbit (U V W : Rot E) :
    ud (U*W*U⁻¹) (V*W*V⁻¹) = ce W (U⁻¹*V) := by
  rw [← ud.probe,commutatorElement_def,commutatorElement_def,ud.right]

theorem Tight.shift {i : I} (h : Tight b (fun j => (R i)⁻¹*R j) ρ) : Tight b R ρ := by
  intro x hx y hy
  exact (ud.left _ _ _).symm.trans_le (h x hx y hy)

variable {P D : Finset (Rot E)}

theorem Detects.differences (test : Detects P D ε δ)
    (rec : ∀ W ∈ P, Tight b (fun i => ⁅R i,W⁆) ε)
    {i j : I} (hi : i ∈ b) (hj : j ∈ b) :
    ∀ W ∈ D, ce W ((R i)⁻¹*R j) ≤ δ :=
  test _ (fun W w => (ud.probe _ _ _).symm.trans_le (rec W w i hi j hj))

theorem Detects.translates (test : Detects P D ε δ)
    (rec : ∀ W ∈ P, Tight b (fun i => R i*W*(R i)⁻¹) ε)
    {i j : I} (hi : i ∈ b) (hj : j ∈ b) :
    ∀ W ∈ D, ce W ((R i)⁻¹*R j) ≤ δ :=
  test _ (fun W w => (ud.orbit _ _ _).symm.trans_le (rec W w i hi j hj))

end Sketch
end BGT.Gap.Power.Rotations
