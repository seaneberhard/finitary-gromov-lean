/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOpening

/-! Joining exact rotations after a two-sided split. -/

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
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E}

def pair (P : Submodule ℝ E) (U : Rot P) (V : Rot Pᗮ) : Rot E where
  toLinearEquiv := let e := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
                   (e.symm.trans (U.toLinearEquiv.prodCongr V.toLinearEquiv)).trans e
  norm_map' := by
    let e := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
    intro x
    obtain ⟨⟨v,w⟩,rfl⟩ := e.surjective x
    change ‖e ((U.toLinearEquiv.prodCongr V.toLinearEquiv) (e.symm (e (v,w))))‖ = _
    rw [e.symm_apply_apply]
    change ‖(U v:E) + V w‖ = ‖(v:E) + w‖
    rw [← sq_eq_sq₀ (by positivity) (by positivity),pyth,pyth,U.norm_map,V.norm_map]

theorem pair_apply (U : Rot P) (V : Rot Pᗮ) (v : P) (w : Pᗮ) :
    pair P U V ((v:E)+w) = (U v:E) + V w := by
  let e := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
  change e ((U.toLinearEquiv.prodCongr V.toLinearEquiv) (e.symm (e (v,w)))) = _
  rw [e.symm_apply_apply]
  rfl

theorem on_both {X Y : Rot E} (P : Submodule ℝ E)
    (h : ∀ v : P, ∀ w : Pᗮ, X ((v:E)+w) = Y ((v:E)+w)) : X = Y := by
  ext x
  have a := h (P.orthogonalProjectionOnto x) (Pᗮ.orthogonalProjectionOnto x)
  have e : (P.orthogonalProjectionOnto x:E)+Pᗮ.orthogonalProjectionOnto x = x :=
    starProjection_add_starProjection_orthogonal (K := P) x
  rwa [e] at a

theorem pair_one (P : Submodule ℝ E) : pair P 1 1 = 1 := by
  apply on_both P
  intro v w
  rw [pair_apply]
  rfl

theorem pair_mul (U A : Rot P) (V B : Rot Pᗮ) :
    pair P (U*A) (V*B) = pair P U V * pair P A B := by
  apply on_both P
  intro v w
  change _ = pair P U V (pair P A B _)
  rw [pair_apply,pair_apply,pair_apply]
  rfl

end Front
end BGT.Gap.Power.Rotations
