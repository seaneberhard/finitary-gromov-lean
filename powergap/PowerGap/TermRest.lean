/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandAxes

/-! A correction preserving also the unused spectral axes. -/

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
variable {c : Finset (Finset (Spectrum.Axis E))}

def tailAxes (Y : Rot E) (c : Finset (Finset (Spectrum.Axis E))) (_ : Unit) :
    Submodule ℝ E := axis (angleBasis Y) (univ \ c.biUnion id)

theorem tailAxes_rank (Y : Rot E) (i : Unit) :
    finrank ℝ (tailAxes Y c i) = (univ \ c.biUnion id).card := axis_rank _ _

theorem tailAxes_gap (f : Spectrum.Selection (angleValues Y) g m c) :
    Rotations.Separated (univ \ c.biUnion id) (angleValues Y) g := by
  intro i h j k
  have v : j ∈ c.biUnion id := by
    by_contra a
    exact k (Finset.mem_sdiff.mpr ⟨mem_univ _,a⟩)
  obtain ⟨s,u,b⟩ := mem_biUnion.mp v
  rw [abs_sub_comm]
  exact f.gaps _ u j b i (fun x => (Finset.mem_sdiff.mp h).2
    (mem_biUnion.mpr ⟨s,u,x⟩))

theorem allAxes_correction (f : Spectrum.Selection (angleValues Y) g m c)
    (pos : 0 < g) (near : ce Y U ≤ ε)
    (fit : dR E^2 * (g⁻¹ * ε) ≤ δ)
    (small : (c.card+1:ℝ)*(2*δ) ≤ 1/2) :
    ∃ V ∈ subspaceGroup (axesIn Y c), V ∈ subspaceGroup (tailAxes Y c) ∧
      ‖op U-op V‖ ≤ 4*(c.card+1:ℝ)*δ := by
  have h := cosine_comm_error near
  have nn : 0 ≤ ε := (ce.nonneg _ _).trans near
  let w := univ \ c.biUnion id
  let t := insert w c
  have p : 0 ≤ δ := (by unfold dR; positivity : 0 ≤ dR E^2*(g⁻¹*ε)).trans fit
  have l (s) (hs : s ∈ t) : commError (axis (angleBasis Y) s).starProjection U ≤ δ := by
    have r : Rotations.Separated s (angleValues Y) g := by
      rcases mem_insert.mp hs with rfl|a
      · exact tailAxes_gap f
      exact f.gaps _ a
    have b := (angle_diag Y).cut r pos h
    rw [Fintype.card_fin] at b
    exact b.trans fit
  have a : (t.card:ℝ) ≤ c.card+1 := by exact_mod_cast card_insert_le w c
  obtain ⟨V,v,z⟩ := summand_correction (R := axis (angleBasis Y))
    (fun _ _ _ _ => axes_commute _ _ _) l p
    ((mul_le_mul_of_nonneg_right a (by positivity)).trans small)
  exact ⟨V,fun i => acts_of_projection (z _ (mem_insert_of_mem i.property)),
    fun _ => acts_of_projection (z _ (mem_insert_self w c)),v.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num)) p)⟩

end Sketch
end BGT.Gap.Power.Rotations
