/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermBoth
public import PowerGap.LocalBlockActions
public import PowerGap.SummandCorrection

/-! An orthogonal correction with exact actions on both subspaces. -/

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

def halfGroup (P : Submodule ℝ E) : Subgroup (Rot E) :=
  subspaceGroup (fun _ : Unit => P)

omit [FiniteDimensional ℝ E] in
theorem half_action (P : Submodule ℝ E) :
    Actions (halfGroup P) (fun _ : Unit => actionAt P) :=
  actions_inside _

omit [FiniteDimensional ℝ E] in
theorem half_shadow (z : X ∈ halfGroup P) :
    Shadows P.subtypeₗᵢ X (actionAt P X) 0 :=
  (show actsInside P X from z ()).witness

omit [FiniteDimensional ℝ E] in
theorem lift_half (z : X ∈ halfGroup P) (a : ud U X ≤ σ) :
    Shadows P.subtypeₗᵢ U (actionAt P X) σ := by
  intro v
  have h : actsInside P X := z ()
  change ‖U (v:E) - (actionAt P X v : E)‖ ≤ _
  rw [← h.eq]
  exact ((op U-op X).le_opNorm (v:E)).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem terminal_correct (p : 0 ≤ ε) (tiny : 2*ε ≤ 1/2)
    (a : commError P.starProjection U ≤ ε) :
    ∃ X ∈ halfGroup P, X ∈ halfGroup Pᗮ ∧ ud U X ≤ 4*ε := by
  obtain ⟨X,v,w⟩ := summand_correction (R:=fun _ : Unit => P) (s:=univ)
    (fun _ _ _ _ => rfl) (fun _ _ => a) p (by simpa using tiny)
  have h := w () (mem_univ _)
  refine ⟨X,fun _ => acts_of_projection h,fun _ => acts_of_projection ?_,?_⟩
  · rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      mul_sub,sub_mul,mul_one,one_mul,h]
  simpa [ud] using v

omit [FiniteDimensional ℝ E] in
theorem half_joint (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) : Both P U (actionAt P X) (actionAt Pᗮ X) σ :=
  ⟨lift_half h a,lift_half w a⟩

omit [FiniteDimensional ℝ E] in
theorem half_joint_close (h : X ∈ halfGroup P) (w : X ∈ halfGroup Pᗮ)
    (a : ud U X ≤ σ) (b : ud (actionAt Pᗮ X) 1 ≤ δ) (dp : 0 ≤ δ) :
    Both P U (actionAt P X) 1 (σ+δ) :=
  ⟨shadows_relax (lift_half h a) (le_add_of_nonneg_right dp),shadows_update (lift_half w a) b⟩

end Sketch
end BGT.Gap.Power.Rotations
