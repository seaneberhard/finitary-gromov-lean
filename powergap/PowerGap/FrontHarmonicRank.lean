/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontHarmonicBound

/-! An explicit Hilbert–Schmidt approximation for harmonic matrices supported on the selected complement. -/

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


def ApproxRank (W : E →L[ℝ] E) (r : ℕ) (δ : ℝ) :=
  ∃ (C : Submodule ℝ E) (Z : E →L[ℝ] E), finrank ℝ C ≤ r ∧
    (∀ x, Z x ∈ C) ∧ ‖vec (W-Z)‖ ≤ δ

theorem harmonic_rank (a : Scaled M) (small : 4*finrank ℝ P ≤ finrank ℝ E)
    (kill : ⟪vec M,vec W⟫ = 0) (w : ‖vec W‖ ≤ 1) (support : Pᗮ.starProjection * W = W)
    (h : RankError (Pᗮ.starProjection * (W-M)) r δ)
    (dim : √(r:ℝ) ≤ α*√(finrank ℝ E:ℝ))
    (fit : √(finrank ℝ E:ℝ)*δ ≤ α) (tiny : α ≤ 1/8) :
    ApproxRank W r (9*α) := by
  rw [mul_sub,support] at h
  obtain ⟨Q,Z,k,f,u⟩ := h
  have lower := (Real.sqrt_le_sqrt (Nat.cast_le.mpr k)).trans dim
  have n := (vec_small u).trans fit
  have m := scalar_small a small kill w f lower n tiny
  refine ⟨Q,Z,k,f,?_⟩
  rw [vec_sub,vec_sub,sub_right_comm] at n
  rw [vec_sub]
  linarith only [n,m,left_hs Pᗮ M,norm_sub_norm_le (vec W-vec Z) (vec (Pᗮ.starProjection*M))]


end Front
end BGT.Gap.Power.Rotations
