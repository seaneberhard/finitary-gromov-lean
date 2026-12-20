/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneBounds
public import PowerGap.LocalNet

/-! A separated family in the original metric remains separated in operator norm after restriction. -/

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

variable [Nontrivial E] [DecidableEq (Rot E)]
variable {σ τ d : ℝ} {L N : Rot P}
variable {I : Type} {A₀ : Finset I} {R : I → Rot E} {F₀ : I → Rot P}

theorem PlaneBounds.separate (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (h : Shadows P.subtypeₗᵢ U L σ) (v : Shadows P.subtypeₗᵢ V N σ)
    (far : 1 < separation U V) : d < ud L N := by
  by_contra! near
  have s : Shadows P.subtypeₗᵢ (U⁻¹*V) (L⁻¹*N) (σ+σ) := h.symm.mul v
  have z := p.price
  have a := p.radius
  rw [← ud.unit_rel] at near
  have q := shadows_on s (near.trans (le_add_of_nonneg_right a)) p.plane.codim
  exact far.not_ge (q.frame_close (by positivity) (by norm_num : (0:ℝ) ≤ 1)
    (by simpa using p.large))

theorem PlaneBounds.injective [DecidableEq (Rot P)]
    (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (sh : ∀ i ∈ A₀, Shadows P.subtypeₗᵢ (R i) (F₀ i) σ)
    (far : ∀ i ∈ A₀, ∀ j ∈ A₀, i ≠ j → 1 < separation (R i) (R j)) :
    (A₀.image F₀).card = A₀.card ∧ UDSeparated (A₀.image F₀) d := by
  constructor
  · apply card_image_of_injOn
    intro i hi j hj e
    by_contra ne
    have x := p.separate (sh i hi) (sh j hj) (far i hi j hj ne)
    rw [e,ud,sub_self,norm_zero] at x
    exact x.not_ge p.radius
  intro X h Y k u
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp k
  exact p.separate (sh i hi) (sh j hj) (far i hi j hj (fun e => u (congrArg F₀ e)))

end Sketch
end BGT.Gap.Power.Rotations
