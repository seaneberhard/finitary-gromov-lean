/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Peel
public import PowerGap.RawAction
public import PowerGap.FlatSlice

/-! A weighted sum of row masses is exactly the energy captured by the projection in the first slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 25000000

variable {A B X L : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype L]
  {b : OrthonormalBasis L ℝ (E ⊗[ℝ] E)} {a : L → ℝ} {z : B → (E ⊗[ℝ] E)}

theorem row_sq (P : Submodule ℝ E) (Y : E ⊗[ℝ] E) :
    ⟪Y,firstOp P.starProjection Y⟫ = ‖firstOp P.starProjection Y‖^2 := by
  have f : P.starProjection*P.starProjection = P.starProjection := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.orthogonalProjectionOnto x).prop
  have h := first_move P Y (firstOp P.starProjection Y)
  rw [← first_mul,f] at h
  exact h.symm.trans (real_inner_self_eq_norm_sq (firstOp P.starProjection Y))

theorem sum_rows (diag : Diagonal b (mat (raw z)) a) (P : Submodule ℝ E) :
    ∑ i, a i*‖firstOp P.starProjection (b i)‖^2 =
      ∑ y, ‖firstOp P.starProjection (z y)‖^2 := by
  calc
    _ = ∑ i, ⟪mat (raw z) (b i), firstOp P.starProjection (b i)⟫ := by
      refine sum_congr rfl fun i _ => ?_
      rw [diag.eval,real_inner_smul_left,row_sq]
    _ = ∑ i, ∑ y, ⟪z y,b i⟫*⟪b i,firstOp P.starProjection (z y)⟫ := by
      simp only [raw_at,sum_inner,real_inner_smul_left]
      refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
      rw [← first_move,real_inner_comm (firstOp P.starProjection (z y))]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => (b.sum_inner_mul_inner _ _).trans (row_sq _ _)

theorem reframe_rows (e : X ≃ A × B) (f : OrthonormalBasis A ℝ E) (v : X → E)
    (P : Submodule ℝ E) :
    ∑ y, ‖firstOp P.starProjection (reframe e f v y)‖^2 ≤
      (finrank ℝ P:ℝ)*‖mat (raw v)‖ := by
  classical
  let c := EuclideanSpace.basisFun B ℝ
  let T := assocIsometry ℝ E E (EuclideanSpace ℝ B) (slice e f c v)
  have q := pow_le_pow_left₀ (norm_nonneg _) (first_rank P T) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← marginal_norm] at q
  unfold T at q
  rw [slice_cov,pair_norm (f.tensorProduct c),Fintype.sum_prod_type,sum_comm] at q
  simpa only [pair_norm f,first_apply,OrthonormalBasis.tensorProduct_apply,
    ← mat_slice,slice,pack_at] using q

end Sketch
end BGT.Gap.Power.Rotations
