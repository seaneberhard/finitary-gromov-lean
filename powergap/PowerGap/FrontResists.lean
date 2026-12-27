/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFees
public import PowerGap.FrontMerge
public import PowerGap.FrontActions

/-! A successful block withstands both concentration and a common split after any allowed loss of labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [Finite I] {r h i z g : ℕ} {t t₀ : Finset I}
    [FiniteDimensional ℝ E] {a : Schedule n 1 r 0}

def Resists (s : Finset I) (B : I → Rot E) (r h : ℕ) (δ : ℝ) : Prop :=
  ∀ t, Shrink s t (2^(r*h)) →
    2^(finrank ℝ E*h) < price t B (1/4000) ∧
    ∀ b ∈ t, ∀ P : Submodule ℝ E, r ≤ finrank ℝ P → r ≤ finrank ℝ Pᗮ →
      ¬ (Preserves t B (B b) P δ ∧ Preserves t B (B b) Pᗮ δ)

def Success (a : Schedule n 1 r 0) (q h : ℕ) (s₀ : Finset I) (A : I → Rot F) : Prop :=
  ∃ (i : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (s : Finset I) (B : I → Rot E) (L R : E →ₗᵢ[ℝ] F),
    s ⊆ s₀ ∧ s.Nonempty ∧ q < finrank ℝ E ∧ finrank ℝ E + i*r ≤ n ∧
    Tracks s A B L R (a.δ i) ∧ Resists s B r h (a.τ i)

def Closed (s : Finset I) (B : I → Rot E) (q r h : ℕ) (η : ℝ) :=
  ∃ t, Shrink s t (2^fee (finrank ℝ E) r h) ∧ Leaves t B q r η

theorem stop_or_split (ne : s.Nonempty) (d : r ≤ finrank ℝ E) (pos : 0 ≤ η)
    (miss : q < finrank ℝ E → ¬ Resists s B r h δ) :
    Closed s B q r h η ∨
    ∃ t, Shrink s t (2^(r*h)) ∧ ∃ b ∈ t, ∃ P : Submodule ℝ E,
      r ≤ finrank ℝ P ∧ r ≤ finrank ℝ Pᗮ ∧ Preserves t B (B b) P δ ∧
        Preserves t B (B b) Pᗮ δ := by
  by_cases small : finrank ℝ E ≤ q
  · exact .inl ⟨s,stay ne _,Leaves.stop d pos (.inl small)⟩
  have u := miss (lt_of_not_ge small)
  unfold Resists at u
  push Not at u
  obtain ⟨t,ht,f⟩ := u
  by_cases poor : price t B (1/4000) ≤ 2^(finrank ℝ E*h)
  · exact .inl (freeze d pos ht poor)
  exact .inr ⟨t,ht,f (lt_of_not_ge poor)⟩

end Front
end BGT.Gap.Power.Rotations
