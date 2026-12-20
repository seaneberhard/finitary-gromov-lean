/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneTrace
public import PowerGap.PlaneCommon
public import PowerGap.PlaneSwitch

/-! Passing from the trace dichotomy on original words to a commutator bound on compressed words. -/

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

/-- A plane accompanied by its two word envelopes. The outer envelope contains
all relatives that will need a phase estimate. -/
structure PlaneBounds (J K : E →L[ℝ] E) (D S C : Finset (Rot E))
    (P : Submodule ℝ E) (r : ℕ) (η ε δ ρ σ d τ : ℝ) : Prop where
  arc : ArcControl E C J K r η δ ρ
  plane : CommonPlane D S P r η ε
  left : ∀ V ∈ D, J*op V = op V*J
  letter : D ⊆ C
  diff : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ C
  pair : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ S
  bracket : ∀ U ∈ D, ∀ V ∈ D, (V*U)⁻¹*(U*V) ∈ S
  pos : 0 ≤ ε
  radius : 0 ≤ d
  price : 0 ≤ σ
  large : 8*((160*r:ℕ):ℝ)+2*dR E*(σ+σ+(d+d))^2 ≤ dR E
  slack : (σ+σ)+(σ+σ)+ε ≤ τ

theorem PlaneBounds.above (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (w : Shadows P.subtypeₗᵢ U L σ) (near : ud L 1 ≤ d) :
    1/100 < bias J U := by
  have h := p.price
  have g := p.radius
  exact shadows_high J (shadows_relax w (le_add_of_nonneg_right h))
    (near.trans (le_add_of_nonneg_right g)) p.plane.codim (by positivity) p.large

theorem PlaneBounds.move (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (a : U ∈ D) (b : V ∈ D)
    (w : Shadows P.subtypeₗᵢ U L σ) (v : Shadows P.subtypeₗᵢ V N σ)
    (near : ud L 1 ≤ d) : ce L N ≤ τ := by
  obtain ⟨u,_,f⟩ := p.arc.phase (p.letter a) (p.above w near)
  have k := p.plane.active _ (p.bracket U a V b) (f.switch p.arc.scalar p.arc.nonneg (p.left V b))
  have z := p.price
  have s : Shadows P.subtypeₗᵢ ((V*U)⁻¹*(U*V)) ((N*L)⁻¹*(L*N)) ((σ+σ)+(σ+σ)) :=
    (v.mul w).symm.mul (w.mul v)
  have c := shadows_unit s k (by positivity) p.pos
  rw [ud.unit_rel,ud.symm] at c
  exact c.trans p.slack

end Sketch
end BGT.Gap.Power.Rotations
