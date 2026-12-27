/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWindowCapture

/-! All almost invariant subspaces of the complementary space have a much smaller dimension bound. -/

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


omit [DecidableEq (Rot E)] in
theorem Extension.residual_rank (z : Extension J K D P C r N η σ δ)
    (lo : 0 ≤ δ) (tiny : δ ≤ 1/4) (sub : T ≤ Pᗮ)
    (rank : finrank ℝ T ≤ r) (fix : Fixed D id T.starProjection η) :
    N*finrank ℝ T ≤ r := by
  have u : AlmostIn P C δ := by
    refine ⟨lo,tiny,?_,?_⟩
    · intro x hx
      rw [proj_zero (z.le hx),norm_zero]
      exact mul_nonneg lo (norm_nonneg _)
    intro x hx
    rw [perp_zero (orthogonal_le z.le hx),norm_zero]
    exact mul_nonneg lo (norm_nonneg _)
  have w := u.rank_sum (contained z.cap lo tiny rank fix) sub
  have f : finrank ℝ P + finrank ℝ (extra P C) = finrank ℝ C :=
    finrank_add_inf_finrank_orthogonal z.le
  exact (Nat.mul_le_mul_left N (by omega : finrank ℝ T ≤ finrank ℝ (extra P C))).trans z.added


end Front
end BGT.Gap.Power.Rotations
