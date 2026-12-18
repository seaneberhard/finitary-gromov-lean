/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpectralMinor

/-! The degree of the order-h elementary symmetric sum costs h times the degree of the input. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

theorem elem_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (z : I → A → ℝ) {h : ℕ}
    (lim : h ≤ Fintype.card A) (mem : z ∈ liftRows b W) :
    (fun i => elemSum (z i) h) ∈ W ^ h := by
  classical
  let M (i : I) := specMatrix (b i) c (z i)
  let det (s : Finset A) (i : I) :=
    ((M i).submatrix (Subtype.val : s → A) (Subtype.val : s → A)).det
  have e : (fun i => elemSum (z i) h) =
      ∑ s ∈ (univ : Finset A).powersetCard h, det s := by
    ext i
    rw [Finset.sum_apply,← specMatrix_minor (b i) c _ lim]
    rfl
  rw [e]
  apply Submodule.sum_mem
  intro s hs
  let N : Matrix s s (I → ℝ) := Matrix.of fun j k i => M i j k
  have q : N.det ∈ W ^ Fintype.card s :=
    row_det N fun j k => mem (c k) (c j)
  rw [Fintype.card_coe,(mem_powersetCard.mp hs).2] at q
  have r : det s = N.det := by
    ext i
    rw [eval_det]
    rfl
  exact r.symm ▸ q

theorem double_det_degree [FiniteDimensional ℝ E] (c : OrthonormalBasis A ℝ E)
    (b : I → OrthonormalBasis A ℝ E) (g : I → A → A → ℝ)
    (mem : ∀ x y : E,
      (fun i j => ⟪specOp (b i) (g i j) x,y⟫) ∈ liftRows b W) :
    (fun i j => ∏ k, g i j k) ∈ liftRows b (W ^ Fintype.card A) := by
  classical
  let M : Matrix A A (I → A → ℝ) :=
    Matrix.of fun k l i j => specMatrix (b i) c (g i j) k l
  have q : M.det ∈ (liftRows b W) ^ Fintype.card A :=
    row_det M fun k l => mem (c l) (c k)
  have e : M.det = fun i j => ∏ k, g i j k := by
    ext i j
    rw [eval_det,eval_det,← specMatrix_det (b i) c (g i j)]
    rfl
  rw [← e]
  exact liftRows_pow b _ q

end Sketch
end BGT.Gap.Power.Rotations
