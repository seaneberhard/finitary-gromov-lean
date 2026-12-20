/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneFine
public import PowerGap.PlaneLetters

/-! Joint bounds on fine packings and on commutators after passage to short products. -/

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

variable [Nontrivial E] [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {σ d τ : ℝ} {C₀ : Finset (Rot P)} {L : ℕ}

theorem PlaneBounds.restrictions
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (a : ∀ X ∈ C₀^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (e : τ ≤ η) (price : (l+3)*2 ≤ L) :
    CentralGap C₀ k d τ ∧ FineCells (C₀^k) η d (2^L) := by
  refine ⟨p.gap a,?_⟩
  intro T sub b X x small
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) price)
  apply p.fine a T sub _ X x small
  exact fun U u V v ne => e.trans_lt (b _ u _ v ne)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem lifted_alphabet (one : 1 ∈ T) (sym : T⁻¹ = T) (nn : 0 ≤ ε)
    (a : ∀ X ∈ C₀, ∃ U ∈ T, Shadows P.subtypeₗᵢ U X ε)
    (inside : T^k ⊆ D) (length : (k:ℝ)*ε ≤ σ) :
    ∀ X ∈ (addInverses C₀)^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ := by
  intro X x
  obtain ⟨U,u,f⟩ := shadows_word (addInverses_lift one sym nn a) _ _ x
  exact ⟨U,inside u,shadows_relax f length⟩

end Sketch
end BGT.Gap.Power.Rotations
