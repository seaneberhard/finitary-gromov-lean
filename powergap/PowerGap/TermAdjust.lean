/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermRest
public import PowerGap.TermMatch
public import PowerGap.LocalNet

/-! Adjusting the action on the plane preserves separation and gives a simultaneous lift. -/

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

variable {c : Finset (Finset (Spectrum.Axis P))}

theorem MatchWord.adjust (a : MatchWord T P L X ε δ)
    (f : Spectrum.Selection (angleValues L) g m c)
    (pos : 0 < g) (fit : dR P^2*(g⁻¹*ε) ≤ η) (small : (c.card+1:ℝ)*(2*η) ≤ 1/2)
    (ep : 0 ≤ ε) (dp : 0 ≤ δ)
    (cost : ε+δ+4*(c.card+1:ℝ)*η ≤ σ) :
    ∃ N ∈ subspaceGroup (axesIn L c), N ∈ subspaceGroup (tailAxes L c) ∧
      Both P X N 1 σ ∧ ∃ U ∈ T, Both P U N 1 σ := by
  obtain ⟨N,n,t,b⟩ := allAxes_correction f pos ((ce.symm _ _).le.trans a.align) fit small
  have price := (norm_nonneg _).trans b
  have h (U : Rot E) (z : ud U X ≤ ε) : Both P U N 1 σ := by
    have i := half_joint_close a.left a.right z a.short dp
    exact ⟨shadows_relax (shadows_update i.main b) cost,
      shadows_relax i.tail ((le_add_of_nonneg_right price).trans cost)⟩
  obtain ⟨U,u,q⟩ := a.lift
  exact ⟨N,n,t,h X (by simpa [ud] using ep),U,u,h U q⟩

variable [DecidableEq (Rot P)]

theorem adjusted_injective
    {i : Type} {s : Finset i} {A : i → Rot E} {F' : i → Rot P}
    (h : ∀ x ∈ s, Both P (A x) (F' x) 1 σ)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < ud (A x) (A y))
    (sp : 0 ≤ σ) (dp : 0 ≤ δ) (room : 4*σ+δ ≤ ε) :
    (s.image F').card = s.card ∧ UDSeparated (s.image F') δ := by
  have far (x) (a : x ∈ s) (y) (b : y ∈ s) (z : x ≠ y) : δ < ud (F' x) (F' y) := by
    by_contra! d
    exact (sep _ a _ b z).not_ge
      (((h _ a).distance (h _ b) sp d (le_refl _)).trans (by simpa [ud] using room))
  constructor
  · refine card_image_of_injOn (fun i a j b e => ?_)
    by_contra ne
    have t := far _ a _ b ne
    rw [e,ud,sub_self,norm_zero] at t
    exact t.not_ge dp
  intro X x Y y e
  obtain ⟨i,a,rfl⟩ := mem_image.mp x
  obtain ⟨j,b,rfl⟩ := mem_image.mp y
  exact far _ a _ b (fun t => e (congrArg _ t))

end Sketch
end BGT.Gap.Power.Rotations
