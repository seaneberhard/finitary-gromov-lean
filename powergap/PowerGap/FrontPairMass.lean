/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthMass

/-! Bound the compressed mass of any family in the supported harmonic space by two one-slot estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable [Finite I] {L₀ : Submodule ℝ (E ⊗[ℝ] E)}
    {Ω : Type} {T₀ : Finset Ω} {y : Ω → (E ⊗[ℝ] E)} {μ : ℝ}

theorem Selected.pair_mass (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (small : finrank ℝ L₀ ≤ t^31499700)
    (near : Fixed (relatives u B) (fun U => congrIsometry U U) L₀.starProjection σ)
    (sp : 0 ≤ σ) (fee : 4*σ ≤ testScale t * rankTime t k η i)
    (harm : ∀ x ∈ L₀, PairHarmonic J K x)
    (supp : ∀ x ∈ L₀, Pᗮ.starProjection * mat x = mat x)
    (mem : ∀ j ∈ T₀, y j ∈ L₀) (size : ∑ j ∈ T₀, ‖y j‖^2 ≤ μ) (mp : 0 < μ)
    (Q : Submodule ℝ E)
    (left : (finrank ℝ E:ℝ)*‖∑ j ∈ T₀, lg (squash Q (y j))‖ ≤ 3*μ)
    (right : (finrank ℝ E:ℝ)*‖∑ j ∈ T₀, rg (squash Q (y j))‖ ≤ 3*μ) :
    ∑ j ∈ T₀, ‖vec (squash Q (y j))‖^2 ≤ 171*((power t 11200000)⁻¹)^2*μ := by
  have p : (0:ℝ) < finrank ℝ E := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  refine fourth_mass (r:=t^31500000) ?_ mem size p z.mass_scale.1 mp left right
  intro x hx nx
  exact (d.matrix_space z stop small near sp fee x hx nx (harm x hx) (supp x hx)).shrink
    Q.starProjection_norm_le Q.starProjection_norm_le


end Front
end BGT.Gap.Power.Rotations
