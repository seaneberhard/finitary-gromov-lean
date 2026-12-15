import Vtlean.Finitary.MatrixProjectiveCharacter
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Actual proper invariant subspaces for nilpotent matrix actions -/

namespace Vtlean.Finitary

open Matrix

variable {G : Type*} [Group G]

/-- A nonscalar actual invertible matrix has a proper eigenspace at every
scalar. A full eigenspace would recover a literal scalar matrix column by column. -/
theorem matrix_eigenspace_ne_top_of_not_center {n : ℕ}
    (M : GeneralLinearGroup (Fin n) ℂ)
    (hM : M ∉ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) (μ : ℂ) :
    Module.End.eigenspace M.val.mulVecLin μ ≠ ⊤ := by
  intro htop
  apply hM
  apply GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  refine ⟨μ, ?_⟩
  ext i j
  have hv : Pi.single j 1 ∈ Module.End.eigenspace M.val.mulVecLin μ :=
    htop ▸ Submodule.mem_top
  have heq := congrFun (Module.End.mem_eigenspace_iff.mp hv) i
  simpa [Matrix.mulVec_single_one, Matrix.scalar_apply, Matrix.diagonal_apply,
    Pi.single_apply, eq_comm] using heq.symm

/-- Exact matrix commutation preserves every actual eigenspace. -/
theorem matrix_eigenspace_invariant_of_commute {n : ℕ}
    (M N : GeneralLinearGroup (Fin n) ℂ) (hcomm : Commute M N) (μ : ℂ)
    (v : Fin n → ℂ) (hv : v ∈ Module.End.eigenspace M.val.mulVecLin μ) :
    N.val *ᵥ v ∈ Module.End.eigenspace M.val.mulVecLin μ := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  change M.val *ᵥ v = μ • v at hv
  have hm : M.val * N.val = N.val * M.val := congrArg Units.val hcomm.eq
  change M.val *ᵥ (N.val *ᵥ v) = μ • (N.val *ᵥ v)
  rw [Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- Nilpotency and a genuinely nonscalar actual image give a constructed
normal finite-index subgroup and a nonzero proper invariant eigenspace.
The finite scalar character and its kernel are derived internally. -/
theorem nilpotent_nonScalar_exists_finiteIndex_invariant_eigenspace
    [Group.IsNilpotent G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ)
    (hnon : ∃ g, ρ g ∉ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) :
    ∃ (g : G) (μ : ℂ) (K : Subgroup G), K.Normal ∧ K.FiniteIndex ∧ K.index ≤ n ∧
      Module.End.HasEigenvalue (ρ g).val.mulVecLin μ ∧
      Module.End.eigenspace (ρ g).val.mulVecLin μ ≠ ⊤ ∧
      Module.finrank ℂ (Module.End.eigenspace (ρ g).val.mulVecLin μ) < n ∧
      ∀ h ∈ K, ∀ v ∈ Module.End.eigenspace (ρ g).val.mulVecLin μ,
        (ρ h).val *ᵥ v ∈ Module.End.eigenspace (ρ g).val.mulVecLin μ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨g, hg, hc⟩ := nilpotent_exists_projectively_central_noncentral_image ρ hnon
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ g).val.mulVecLin
  let χ := matrixProjectiveCharacter hn ρ g hc
  have hproper := matrix_eigenspace_ne_top_of_not_center (ρ g) hg μ
  refine ⟨g, μ, χ.ker, inferInstance,
    matrixProjectiveCharacter_ker_finiteIndex hn ρ g hc,
    matrixProjectiveCharacter_ker_index_le hn ρ g hc, hμ, hproper, ?_, ?_⟩
  · simpa using Submodule.finrank_lt hproper
  · intro h hh v hv
    exact matrix_eigenspace_invariant_of_commute (ρ g) (ρ h)
      (matrixProjectiveCharacter_ker_commute hn ρ g hc h hh).symm μ v hv

/-- If every actual matrix is scalar, every actual subspace is invariant. -/
theorem matrix_subspace_invariant_of_center {n : ℕ}
    (M : GeneralLinearGroup (Fin n) ℂ)
    (hM : M ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ))
    (W : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ) (hv : v ∈ W) : M.val *ᵥ v ∈ W := by
  rw [GeneralLinearGroup.center_eq_range_scalar] at hM
  obtain ⟨u, rfl⟩ := hM
  have hs : (GeneralLinearGroup.scalar (Fin n) u).val *ᵥ v = (u : ℂ) • v := by
    exact Matrix.diagonal_const_mulVec _ _
  rw [hs]
  exact W.smul_mem _ hv

/-- In dimension greater than one an actual nilpotent
matrix action always has a nonzero proper subspace invariant on an actual
normal finite-index subgroup. This is a discrete group result. -/
theorem nilpotent_exists_finiteIndex_proper_invariant_subspace
    [Group.IsNilpotent G] {n : ℕ} (hn : 1 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) :
    ∃ (K : Subgroup G) (W : Submodule ℂ (Fin n → ℂ)), K.Normal ∧ K.FiniteIndex ∧ K.index ≤ n ∧
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ Module.finrank ℂ W < n ∧
      ∀ h ∈ K, ∀ v ∈ W, (ρ h).val *ᵥ v ∈ W := by
  classical
  by_cases hscalar : ∀ g, ρ g ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)
  · let i : Fin n := ⟨0, by omega⟩
    let v : Fin n → ℂ := Pi.single i 1
    let W : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {v}
    have hv : v ≠ 0 := by
      intro h
      have hi := congrFun h i
      simp only [v, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at hi
    have hdim : Module.finrank ℂ W = 1 := finrank_span_singleton hv
    have hbot : W ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hdim
      omega
    have htop : W ≠ ⊤ := by
      intro ht
      have hh := hdim
      rw [ht, finrank_top] at hh
      simp only [Module.finrank_pi, Fintype.card_fin] at hh
      omega
    refine ⟨⊤, W, inferInstance, inferInstance, ?_, hbot, htop, by omega, ?_⟩
    · simp only [Subgroup.index_top]; omega
    · intro h _ x hx
      exact matrix_subspace_invariant_of_center (ρ h) (hscalar h) W x hx
  · have hnon : ∃ g, ρ g ∉ Subgroup.center (GeneralLinearGroup (Fin n) ℂ) := by
      simpa only [not_forall] using hscalar
    obtain ⟨g, μ, K, hKnormal, hKindex, hKbound, hμ, hproper, hdim, hstable⟩ :=
      nilpotent_nonScalar_exists_finiteIndex_invariant_eigenspace (by omega : 0 < n) ρ hnon
    exact ⟨K, Module.End.eigenspace (ρ g).val.mulVecLin μ,
      hKnormal, hKindex, hKbound, hμ, hproper, hdim, hstable⟩

end Vtlean.Finitary
