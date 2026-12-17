/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalCut

/-! A real spectral multiplier on a fixed orthonormal basis. Exact algebraic identities follow by testing basis vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap
open scoped RealInnerProductSpace

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis ι ℝ E}
  {D F X : E →L[ℝ] E} {a c : ι → ℝ} {k : ℝ}

omit [FiniteDimensional ℝ E] in
theorem basis_ext (b : OrthonormalBasis ι ℝ E) (h : ∀ i, D (b i) = F (b i)) : D = F := by
  ext v
  conv => lhs; rw [← b.sum_repr' v]
  conv => rhs; rw [← b.sum_repr' v]
  simp only [map_sum,map_smul,h]

def basisOp (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) : E →L[ℝ] E :=
  (b.toBasis.constr ℝ (fun i => a i • b i)).toContinuousLinearMap

theorem basisOp_apply (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (i : ι) :
    basisOp b a (b i) = a i • b i := by
  change b.toBasis.constr ℝ (fun j => a j • b j) (b.toBasis i) = _
  rw [Module.Basis.constr_basis]

theorem basis_diagonal (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) :
    Diagonal b (basisOp b a) a := by
  refine ⟨?_,basisOp_apply b a⟩
  intro v w
  change ⟪basisOp b a v,w⟫ = ⟪v,basisOp b a w⟫
  have test (i j : ι) : ⟪basisOp b a (b i),b j⟫ = ⟪b i,basisOp b a (b j)⟫ := by
    rw [basisOp_apply,basisOp_apply,real_inner_smul_left,real_inner_smul_right]
    by_cases eq : i = j
    · rw [eq]
    rw [b.orthonormal.inner_eq_zero eq,mul_zero,mul_zero]
  rw [← b.sum_repr' v,← b.sum_repr' w]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,test]

theorem Diagonal.adj (h : Diagonal b D a) : adjoint D = D :=
  isSelfAdjoint_iff_isSymmetric.mpr h.symm

omit [FiniteDimensional ℝ E] in
theorem Diagonal.commutes (d : Diagonal b D a) (f : Diagonal b F c)
    (kp : 0 ≤ k) (lip : ∀ i j, |c i-c j| ≤ k*|a i-a j|)
    (comm : D*X = X*D) : F*X = X*F := by
  have e := d.functional (X := X) f kp lip (show ‖D*X-X*D‖ ≤ 0 by simp [comm])
  simpa [sub_eq_zero] using e

theorem proj_adj (P : Submodule ℝ E) : adjoint P.starProjection = P.starProjection :=
  isSelfAdjoint_iff_isSymmetric.mpr P.starProjection_isSymmetric

theorem transpose_mul (D F : E →L[ℝ] E) : adjoint (D * F) = adjoint F * adjoint D :=
  adjoint_comp D F

end BGT.Gap.Power.Rotations
