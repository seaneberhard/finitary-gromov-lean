/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProtectedSpread

/-! Two successive harmonic projections for which the product of the losses is small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}


variable {m : ℝ}

structure TwiceSpread (L : Submodule ℝ (E ⊗[ℝ] F)) (l m : ℝ) (r : ℕ) : Prop where
  spread : Spread L l
  protect : ∀ P : Submodule ℝ E, finrank ℝ P ≤ r →
    ∀ H ∈ L, m*‖firstOp P.starProjection H‖ ≤ ‖H‖/20
  large : 100 ≤ m
  positive : 1 ≤ l
  square : l ≤ m^2
  thin : 40*m*√(r:ℝ) ≤ √(finrank ℝ E:ℝ)

theorem cut_inner (P : Submodule ℝ E) (T W : E ⊗[ℝ] F) :
    ⟪firstOp P.starProjection T,W⟫ =
    ⟪firstOp P.starProjection T,firstOp P.starProjection W⟫ := by
  have a : P.starProjection*P.starProjection = P.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x)
  rw [← first_move P (firstOp P.starProjection T),← first_mul,a]

theorem TwiceSpread.pair (a : TwiceSpread L l m r) (rank : finrank ℝ P ≤ r)
    (hz : Z ∈ Lᗮ) (hw : W = firstOp Pᗮ.starProjection Z) (hh : H = L.starProjection W) :
    m*‖H‖ ≤ ‖firstOp P.starProjection Z‖/20 := by
  have h : H ∈ L := hh.symm ▸ L.starProjection_apply_mem W
  have q := a.protect P rank H h
  by_cases z : H = 0
  · rw [z,norm_zero,mul_zero]
    positivity
  have v : ‖H‖^2 ≤ ‖firstOp P.starProjection H‖*‖firstOp P.starProjection Z‖ := by
    rw [projection_pair hz P hw hh,cut_inner]
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm (𝕜 := ℝ) (firstOp P.starProjection H) (firstOp P.starProjection Z)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  have p : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 100).trans a.large
  linarith only [mul_le_mul_of_nonneg_right q (norm_nonneg (firstOp P.starProjection Z)),
    mul_le_mul_of_nonneg_left v p]

end Sketch
end BGT.Gap.Power.Rotations
