/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairDist

/-! Gluing two corrected families using a common target isometry and an additive error. -/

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
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {M : Rot E}
    {D : I → Rot P} {T : I → Rot Pᗮ}

theorem assemble_price (a : Follows s B M P D δ) (b : Follows s B M Pᗮ T δ)
    (pos : 0 ≤ δ) {i : I} (hi : i ∈ s) :
    ‖op (B i) - op (M * pair P (D i) (T i))‖ ≤ 2*δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let v := P.orthogonalProjectionOnto z
  let w := Pᗮ.orthogonalProjectionOnto z
  have e : (v:E)+w = z := starProjection_add_starProjection_orthogonal (K:=P) z
  change ‖B i z - M (pair P (D i) (T i) z)‖ ≤ _
  rw [← e,pair_apply]
  exact assembled pos a b hi v w

theorem join_price (a : Follows s B M P D δ) (b : Follows s B M Pᗮ T δ)
    (pos : 0 ≤ δ) {i : I} (hi : i ∈ s)
    {G U : Rot P} {H V : Rot Pᗮ}
    (u : ‖op (D i)-op (G*U)‖ ≤ η) (v : ‖op (T i)-op (H*V)‖ ≤ η) :
    ‖op (B i) - op (M * pair P G H * pair P U V)‖ ≤ 2*δ+η := by
  rw [mul_assoc,← pair_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (op (M * pair P (D i) (T i))) _).trans
    (add_le_add (assemble_price a b pos hi) ?_)
  rw [left_eq]
  exact pair_bound u v

end Front
end BGT.Gap.Power.Rotations
