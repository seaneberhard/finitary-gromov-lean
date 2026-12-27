/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRankConclusion

/-! The spectral cut of StableCut.lean with an exact range constraint and explicit rank bound. -/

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
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}


theorem support_cut {θ : ℝ} (q : Below W Q θ)
    (symm : W.toLinearMap.IsSymmetric)
    (support : ∀ x, W x ∈ Pᗮ)
    (moves : Fixed D id W ε)
    (gp : 0 < g) (tp : 0 ≤ θ) :
    ∃ R : Submodule ℝ E, R ≤ Pᗮ ∧ finrank ℝ R ≤ finrank ℝ Q ∧
      Below W R (θ+(finrank ℝ E:ℝ)*g) ∧
      Fixed D id R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*ε)) := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => a i-θ) gp
  let u : Finset (Fin (finrank ℝ E)) := {i | θ+x < a i}
  have low (i) (hi : i ∉ u) : a i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ a i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  have sep : Separated u a g := fun i hi j hj =>
    le_trans (by linarith [high i hi,low j hj] : g ≤ a i-a j) (le_abs_self _)
  have small := rayleigh_rank (P := axis b u)
    (fun _ hy => high_quad d (fun i hi => by linarith [high i hi]) hy) q gp
  rw [Fintype.card_fin] at bound

  refine ⟨axis b u,?_,small,(fun _ hy => low_quad d (fun i hi => by linarith [low i hi]) hy),?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    have y := support (b i)
    rw [d.eval] at y
    have z : a i ≠ 0 := by linarith [high i hi]
    have f := Pᗮ.smul_mem (a i)⁻¹ y
    rwa [inv_smul_smul₀ z] at f
  intro V hv
  have h := d.cut (X:=op V) sep gp (moves V hv)
  rwa [Fintype.card_fin] at h


end Front
end BGT.Gap.Power.Rotations
