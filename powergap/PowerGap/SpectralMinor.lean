/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DeterminantRows
public import PowerGap.SpectralPower

/-! In a fixed basis the elementary symmetric function of the eigenvalues is a sum of principal minors. -/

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
  [Fintype A] [DecidableEq A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable (b c : OrthonormalBasis A ℝ E) (z : A → ℝ)

def specMatrix : Matrix A A ℝ :=
  Matrix.of fun j k => ⟪specOp b z (c k),c j⟫

theorem specMatrix_toMatrix : specMatrix b c z =
    LinearMap.toMatrix c.toBasis c.toBasis (specOp b z).toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix_apply,c.coe_toBasis_repr_apply,c.repr_apply_apply,
    c.coe_toBasis,coe_coe,real_inner_comm]
  rfl

theorem specMatrix_diagonal : specMatrix b b z = Matrix.diagonal z := by
  ext i j
  rw [specMatrix,Matrix.of_apply,specOp_apply,real_inner_smul_left,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases e : i = j
  · subst j
    simp
  · simp [e,Ne.symm e]

theorem specMatrix_det : (specMatrix b c z).det = ∏ j, z j := by
  calc
    _ = (specMatrix b b z).det := by
      rw [specMatrix_toMatrix,specMatrix_toMatrix,LinearMap.det_toMatrix,LinearMap.det_toMatrix]
    _ = _ := by rw [specMatrix_diagonal,Matrix.det_diagonal]

def minorSum (M : Matrix A A ℝ) (h : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset A).powersetCard h, (M.submatrix (Subtype.val : s → A)
    (Subtype.val : s → A)).det

def elemSum (z : A → ℝ) (h : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset A).powersetCard h, ∏ i ∈ s, z i

theorem specMatrix_minor [FiniteDimensional ℝ E] {h : ℕ} (lim : h ≤ Fintype.card A) :
    minorSum (specMatrix b c z) h = elemSum z h := by
  have e : (specMatrix b c z).charpoly = (specMatrix b b z).charpoly := by
    rw [specMatrix_toMatrix,specMatrix_toMatrix,LinearMap.charpoly_toMatrix,
      LinearMap.charpoly_toMatrix]
  have p := congrArg (fun f : Polynomial ℝ => f.coeff (Fintype.card A - h)) e
  rw [Matrix.charpoly_coeff_eq_sum_minors _ h lim,
    Matrix.charpoly_coeff_eq_sum_minors _ h lim] at p
  have y : minorSum (specMatrix b c z) h = minorSum (specMatrix b b z) h :=
    mul_left_cancel₀ (by simp : (-1:ℝ)^h ≠ 0) p
  rw [y,specMatrix_diagonal,minorSum,elemSum]
  refine sum_congr rfl fun s _ => ?_
  have u : (Matrix.diagonal z).submatrix (Subtype.val : s → A)
       (Subtype.val : s → A) = Matrix.diagonal (fun i : s => z i) := by
    ext i j
    simp [Matrix.diagonal_apply]
  rw [u,Matrix.det_diagonal]
  exact Finset.prod_attach s z

end Sketch
end BGT.Gap.Power.Rotations
