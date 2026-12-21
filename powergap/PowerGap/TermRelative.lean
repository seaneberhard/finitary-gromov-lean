/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermMatch
public import PowerGap.LocalChoice
public import PowerGap.TraceBlock

/-! Products of the chosen pairs preserve the alignment and keep short lifts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

omit [FiniteDimensional ℝ E] [Finite I]
variable [DecidableEq (Rot E)]

theorem relative_match
    (inside : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ) (bound : σ+σ ≤ ε)
    (align : ∀ i ∈ s, ∀ j ∈ s, ce ((actionAt P (g' i))⁻¹*actionAt P (g' j)) L ≤ ε)
    (tight : Tight s (fun i => actionAt Pᗮ (g' i)) δ) :
    ∀ X ∈ relatives s g', MatchWord D P L X ε δ := by
  intro X x
  obtain ⟨i,a,j,b,rfl⟩ := unpack x
  have z := (halfGroup P).inv_mem (left i a)
  have y := (halfGroup Pᗮ).inv_mem (right i a)
  refine ⟨(halfGroup P).mul_mem z (left _ b),(halfGroup Pᗮ).mul_mem y (right _ b),
    ⟨_,inside _ a _ b,(ud_pair_bound ((ud.inv _ _).le.trans (corr _ a))
      (corr _ b)).trans bound⟩,?_,?_⟩
  · rw [(half_action P).mul () z (left _ b),(half_action P).inv () (left _ a)]
    exact align _ a _ b
  rw [(half_action Pᗮ).mul () y (right _ b),(half_action Pᗮ).inv () (right _ a),ud.unit_rel]
  exact tight _ a _ b

end Sketch
end BGT.Gap.Power.Rotations
