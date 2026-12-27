/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldCapture

/-! A word close to the identity on the capturing space is close on every almost fixed small subspace. -/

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
variable [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {D : Finset (Rot E)} {r : ℕ}

theorem simultaneous (cap : Captures D id r η δ Q) (d : 0 ≤ δ) (e : 0 ≤ σ)
    (rank : finrank ℝ P ≤ r) (fix : Fixed D id P.starProjection η)
    (near : ∀ v ∈ Q, ‖X v-v‖ ≤ σ*‖v‖) (v : E) (hv : v ∈ P) :
    ‖X v-v‖ ≤ (σ+2*δ)*‖v‖ := by
  have u := (near _ (show Q.starProjection v ∈ Q from
    (Q.orthogonalProjectionOnto v).prop)).trans
      (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le v) e)
  have z := cap.dual rank fix hv d
  have f := norm_sub_le (X (Qᗮ.starProjection v)) (Qᗮ.starProjection v)
  rw [LinearIsometryEquiv.norm_map] at f
  have a : X v-v = (X (Q.starProjection v)-Q.starProjection v) +
      (X (Qᗮ.starProjection v)-Qᗮ.starProjection v) := by
    rw [sub_add_sub_comm,← map_add,starProjection_add_starProjection_orthogonal]
  rw [a]
  refine (norm_add_le _ _).trans ?_
  linarith only [u,z,f]

theorem small_fixed (hard : Rigid D (fun U => op U) r ρ) (tol : η ≤ ρ)
    (small : 2*finrank ℝ P ≤ finrank ℝ E)
    (fix : Fixed D id P.starProjection η) : finrank ℝ P ≤ r := by
  have a := hard P (fun _ hi => (fix _ hi).trans tol)
  have b := P.finrank_add_finrank_orthogonal
  omega

end Front
end BGT.Gap.Power.Rotations
