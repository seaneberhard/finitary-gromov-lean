/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneBounds
public import PowerGap.SummandAxes

/-! A single phase cell of conjugates yields corrected letters preserving all selected summands. -/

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

variable {L N : Rot P} {σ : ℝ}

theorem near_conjugates (w : NearOn ((turn W X)⁻¹*turn W Y) 1 r η) :
    NearOn ((W*(X⁻¹*Y))⁻¹*(X⁻¹*Y*W)) 1 r η := by
  have e : (W*(X⁻¹*Y))⁻¹*(X⁻¹*Y*W) = Y⁻¹*((turn W X)⁻¹*turn W Y)*Y := by
    unfold turn
    group
  rw [e]
  exact w.pull Y

theorem CommonPlane.exchange (p : CommonPlane D S P r η ε)
    (h : Shadows P.subtypeₗᵢ U L (2*ε)) (v : Shadows P.subtypeₗᵢ V N (2*ε))
    (inside : (V*U)⁻¹*(U*V) ∈ S)
    (align : NearOn ((V*U)⁻¹*(U*V)) 1 (r+r) (3*η)) (nn : 0 ≤ ε) :
    ce N L ≤ 9*ε := by
  have s : Shadows P.subtypeₗᵢ ((V*U)⁻¹*(U*V)) ((N*L)⁻¹*(L*N))
      ((2*ε+2*ε)+(2*ε+2*ε)) := (v.mul h).symm.mul (h.mul v)
  have a := shadows_unit s (p.active _ inside align) (by positivity) nn
  rw [ud.unit_rel] at a
  exact a.trans_eq (by ring)

theorem CommonPlane.adjust (p : CommonPlane D S P r η ε)
    (u : U ∈ D) (v : Shadows P.subtypeₗᵢ V N (2*ε))
    (inside : (V*U)⁻¹*(U*V) ∈ S)
    (align : NearOn ((V*U)⁻¹*(U*V)) 1 (r+r) (3*η)) (nn : 0 ≤ ε) (sm : ε < 1)
    {c : Finset (Finset (Spectrum.Axis P))} (f : Spectrum.Selection (angleValues N) g m c)
    (pos : 0 < g) (fit : dR P^2 * (g⁻¹ * (9*ε)) ≤ δ)
    (small : c.card*(2*δ) ≤ 1/2) (cost : 2*ε+4*c.card*δ ≤ σ) :
    ∃ X ∈ subspaceGroup (axesIn N c), Shadows P.subtypeₗᵢ U X σ := by
  obtain ⟨L,h⟩ := plane_polar (p.invariant U u) sm
  have e := p.exchange h v inside align nn
  obtain ⟨X,x,t⟩ := axesIn_correction f pos e fit small
  exact ⟨X,x,shadows_relax (shadows_update h t) cost⟩

end Sketch
end BGT.Gap.Power.Rotations
