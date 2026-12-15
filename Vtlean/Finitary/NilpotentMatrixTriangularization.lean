import Vtlean.Finitary.NilpotentTriangularBasis

/-! # Literal matrix changes of basis for the discrete triangularization theorem -/

namespace Vtlean.Finitary

open Matrix
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The actual basis vectors are the columns of this actual invertible matrix. -/
noncomputable def basisChangeMatrix {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) : GeneralLinearGroup (Fin n) ℂ :=
  GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)).symm b.equivFun.symm)

theorem basisChangeMatrix_coordinateEquiv {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    matrixCoordinateEquiv ℂ (basisChangeMatrix b) = b.equivFun.symm := by
  change (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ))
    (GeneralLinearGroup.toLin (basisChangeMatrix b)) = _
  simp only [basisChangeMatrix, MulEquiv.apply_symm_apply]

theorem basisChangeMatrix_inv_coordinateEquiv {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    matrixCoordinateEquiv ℂ (basisChangeMatrix b)⁻¹ = b.equivFun := by
  change (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ))
    (GeneralLinearGroup.toLin (basisChangeMatrix b)⁻¹) = _
  rw [map_inv, map_inv]
  change (matrixCoordinateEquiv ℂ (basisChangeMatrix b))⁻¹ = _
  rw [basisChangeMatrix_coordinateEquiv]
  rfl

/-- Literal matrix conjugation is exactly the original action's matrix in
the actual chosen basis, with the convention C⁻¹ρ(g)C. -/
theorem basisChangeMatrix_conjugate_val {n : ℕ}
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ)
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (g : G) :
    (matrixConjugateHom ℂ ρ (basisChangeMatrix b) g).val =
      LinearMap.toMatrix b b (matrixLinearAction ρ g).toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have h := matrixConjugateHom_intertwining ℂ ρ (basisChangeMatrix b) g (b j)
  rw [basisChangeMatrix_inv_coordinateEquiv] at h
  have hs : b.equivFun (b j) = Pi.single j 1 := by
    ext k
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  rw [hs, Matrix.mulVec_single_one] at h
  have hi := congrFun h i
  exact hi

/-- Every actual nilpotent complex matrix action is triangular on an actual
normal finite-index subgroup after one constructed scalar change of basis. -/
theorem nilpotent_matrixAction_exists_triangularization [Group.IsNilpotent G]
    {n : ℕ} (ρ : G →* GeneralLinearGroup (Fin n) ℂ) :
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧
      ∃ C : GeneralLinearGroup (Fin n) ℂ,
        ∀ g ∈ K, (matrixConjugateHom ℂ ρ C g).val.IsUpperTriangular := by
  obtain ⟨K, hKnormal, hKindex, b, htri⟩ :=
    nilpotent_linearAction_exists_triangular_basis (matrixLinearAction ρ)
  have hdim : Module.finrank ℂ (Fin n → ℂ) = n := by simp
  let b' := b.reindex (finCongr hdim)
  refine ⟨K, hKnormal, hKindex, basisChangeMatrix b', ?_⟩
  intro g hg
  rw [basisChangeMatrix_conjugate_val]
  exact upperTriangular_toMatrix_reindex_finCongr hdim b _ (htri g hg)

/-- A VN actual matrix image supplies an actual finite-index triangularizing
preimage in the original acting group. -/
theorem vn_image_matrixAction_exists_triangularization {n : ℕ}
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (hVN : Group.IsVirtuallyNilpotent ρ.range) :
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧
      ∃ C : GeneralLinearGroup (Fin n) ℂ,
        ∀ g ∈ K, (matrixConjugateHom ℂ ρ C g).val.IsUpperTriangular := by
  obtain ⟨N, _, hNindex, hNnil⟩ := exists_normal_nilpotent_core hVN
  have := hNindex
  have := hNnil
  let σ := ρ.range.subtype.comp N.subtype
  obtain ⟨L, _, hLindex, C, htri⟩ := nilpotent_matrixAction_exists_triangularization σ
  have := hLindex
  let U := L.map N.subtype
  have : U.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hLindex.index_ne_zero hNindex.index_ne_zero
  let K := U.comap ρ.rangeRestrict
  have : K.FiniteIndex := finiteIndex_comap U ρ.rangeRestrict
  refine ⟨K.normalCore, inferInstance, inferInstance, C, ?_⟩
  intro g hg
  have hk : ρ.rangeRestrict g ∈ L.map N.subtype := K.normalCore_le hg
  obtain ⟨l, hl, heq⟩ := hk
  have heq' : σ l = ρ g := congrArg ρ.range.subtype heq
  have ht := htri l hl
  simpa only [matrixConjugateHom_apply, heq'] using ht

/-- The original integral conjugation action has a proved actual scalar
triangularization whenever its actual integral image is VN. -/
theorem integral_vn_image_exists_triangularization {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (hVN : Group.IsVirtuallyNilpotent (integralConjugation A b).range) :
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧
      ∃ C : GeneralLinearGroup (Fin n) ℂ,
        ∀ g ∈ K, (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular :=
  vn_image_matrixAction_exists_triangularization _ (scalarIntegralConjugation_range_vn A b hVN)

end Vtlean.Finitary
