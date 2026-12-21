/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PowerCorrelation
public import PowerGap.SummandChoice

/-! Selection of many spectral subspaces with a variable bound on the sum of squared traces. -/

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


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable {q r₀ : ℕ} {w ξ : ℝ}

theorem PlaneBounds.weightedSelection
    (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (y : W ∈ D) (light : PairAllowance k W r₀) (sm : ε < 1)
    (small : dR E*(k*(2*ε)+k*(2*ε)) + (160:ℝ)*r ≤ ξ)
    (dim : (k:ℝ)*ξ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*finrank ℝ E*r₀ < m*k)
    (pos : 0 < g) (size : dR E*g ≤ w) (mp : 0 < m)
    (many : 4*(160*r) + 8*q*m ≤ 3*finrank ℝ E) :
    ∃ N : Rot P, Shadows P.subtypeₗᵢ W N (2*ε) ∧
      ∃ c : Finset (Finset (Spectrum.Axis P)), c.card = q ∧
        Spectrum.Selection (angleValues N) g m c := by
  obtain ⟨N,s⟩ := plane_polar (p.plane.invariant _ y) sm
  have a : dR P ≤ dR E := Nat.cast_le.mpr P.finrank_le
  have b : dR Pᗮ ≤ 160*(r:ℝ) := by unfold dR; exact_mod_cast p.plane.codim
  have nn := p.pos
  have h := Spectrum.shadows_weighted s (by positivity) light
    ((add_le_add (mul_le_mul_of_nonneg_right a (by positivity)) b).trans small) dim cost cover
  have z := p.plane.codim
  have x := P.finrank_add_finrank_orthogonal
  obtain ⟨c,e,f,_⟩ := h.chunks pos (by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right a pos.le).trans size) mp
    (s := univ) (q := q) (by intro i _ j hj; exact (hj (mem_univ j)).elim)
    (by rw [card_univ,Fintype.card_fin];omega)
  exact ⟨N,s,c,e,f⟩

end Sketch
end BGT.Gap.Power.Rotations
