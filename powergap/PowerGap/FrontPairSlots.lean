/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSlotCombine

/-! Apply the common one-slot estimate in both orientations, even for subfamilies chosen after compression. -/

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


variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}


theorem Selected.pair_slots (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^58687700) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (decomp : Decomposes S o y) (size : ∑ l ∈ o, ‖y l‖^2 ≤ 1)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S ε)
    (fee : (finrank ℝ E:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (sub : q₀ ⊆ o) :
    (finrank ℝ E:ℝ)*‖∑ l ∈ q₀, lg (squash Cᗮ (y l))‖ ≤ 3 ∧
    (finrank ℝ E:ℝ)*‖∑ l ∈ q₀, rg (squash Cᗮ (y l))‖ ≤ 3 := by
  constructor
  · rw [← slot_lg q₀ (fun l => squash Cᗮ (y l))]
    have a : Factors (fun x y : E => x ⊗ₜ[ℝ] y) y (fun l => adjoint (mat (y l))) := by
      intro l x w
      rw [← vec_inner,vec_mat]
    refine d.slot z cap stop ext decomp a ?_ (fun _ _ => norm_tmul _ _)
      (fun U => ⟨U,fun _ _ => rfl⟩) fix fee sub ?_
    · simpa only [vec_adjoint,vec_mat] using size
    intro l _ x
    change ‖adjoint (Cᗮ.starProjection*mat (y l)*Cᗮ.starProjection) x‖ ≤ _
    rw [transpose_mul,transpose_mul,proj_adj]
    exact Cᗮ.norm_starProjection_apply_le _
  rw [← slot_rg q₀ (fun l => squash Cᗮ (y l))]
  have a : Factors (fun x y : E => y ⊗ₜ[ℝ] x) y (fun l => mat (y l)) :=
    fun l _ _ => (mat_inner (y l) _ _).symm
  refine d.slot z cap stop ext decomp a ?_ (fun x y => by rw [norm_tmul,mul_comm])
    (fun U => ⟨U,fun _ _ => rfl⟩) fix fee sub ?_
  · simpa only [vec_mat] using size
  intro l _ x
  exact Cᗮ.norm_starProjection_apply_le _


end Front
end BGT.Gap.Power.Rotations
