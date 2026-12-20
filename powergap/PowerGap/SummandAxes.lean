/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandChunks
public import PowerGap.SummandCorrection
public import PowerGap.SummandColumns

/-! The corrected orthogonal transformation preserves each chosen spectral summand exactly. -/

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

omit [FiniteDimensional ℝ E] in
theorem cosine_comm_error (h : ce U V ≤ ε) : commError (cosOp U) V ≤ ε := by
  have a := (ce.op_eq U V).ge.trans h
  have b := (ce.op_eq U⁻¹ V).ge.trans ((ce.inv U V).le.trans h)
  rw [cosOp,commError_smul,abs_of_nonneg (by norm_num)]
  linarith only [commError_add a b]

variable {c : Finset (Finset (Spectrum.Axis E))}

def axesIn (Y : Rot E) (c : Finset (Finset (Spectrum.Axis E))) (i : c) : Submodule ℝ E :=
  axis (angleBasis Y) i.val

theorem axesIn_rank (Y : Rot E) (i : c) : finrank ℝ (axesIn Y c i) = i.val.card :=
  axis_rank _ _

theorem axesIn_correction (f : Spectrum.Selection (angleValues Y) g m c)
    (pos : 0 < g) (near : ce Y U ≤ ε)
    (fit : dR E^2 * (g⁻¹ * ε) ≤ δ)
    (small : c.card*(2*δ) ≤ 1/2) :
    ∃ V ∈ subspaceGroup (axesIn Y c), ‖op U-op V‖ ≤ 4*c.card*δ := by
  have h := cosine_comm_error near
  have nn : 0 ≤ ε := (ce.nonneg _ _).trans near
  have l (s) (hs : s ∈ c) : commError (axis (angleBasis Y) s).starProjection U ≤ δ := by
    have b := (angle_diag Y).cut (f.gaps _ hs) pos h
    rw [Fintype.card_fin] at b
    exact b.trans fit
  have p : 0 ≤ δ := (by unfold dR; positivity : 0 ≤ dR E^2*(g⁻¹*ε)).trans fit
  obtain ⟨V,v,w⟩ := summand_correction (R := axis (angleBasis Y))
    (fun _ _ _ _ => axes_commute _ _ _) l p small
  exact ⟨V,fun i => acts_of_projection (w _ i.property),v⟩

end Sketch
end BGT.Gap.Power.Rotations
