import Vtlean.Finitary.CentralCommutatorCharacter
import Vtlean.Finitary.FiniteCharacterKernel
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Finite actual scalar characters from projectively central matrices -/

namespace Vtlean.Finitary

open Matrix
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- In positive dimension the actual unit-scalar matrix homomorphism is
injective; a literal diagonal coordinate already recovers its scalar. -/
theorem matrix_scalar_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (GeneralLinearGroup.scalar (Fin n) : ℂˣ →* GeneralLinearGroup (Fin n) ℂ) := by
  intro u v h
  apply Units.ext
  have hd := congrArg (fun M : GeneralLinearGroup (Fin n) ℂ => M.val ⟨0, hn⟩ ⟨0, hn⟩) h
  simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using hd

/-- The actual matrix centre is identified with the actual unit scalars,
using injectivity and the pinned centre computation. -/
noncomputable def matrixScalarCenterEquiv (n : ℕ) (hn : 0 < n) :
    ℂˣ ≃* Subgroup.center (GeneralLinearGroup (Fin n) ℂ) :=
  (MonoidHom.ofInjective (matrix_scalar_injective n hn)).trans
    (MulEquiv.subgroupCongr GeneralLinearGroup.center_eq_range_scalar.symm)

theorem matrixScalarCenterEquiv_apply (n : ℕ) (hn : 0 < n) (u : ℂˣ) :
    (matrixScalarCenterEquiv n hn u : GeneralLinearGroup (Fin n) ℂ) =
      GeneralLinearGroup.scalar (Fin n) u := rfl

theorem matrixScalarCenterEquiv_symm_spec (n : ℕ) (hn : 0 < n)
    (u : Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) :
    GeneralLinearGroup.scalar (Fin n) ((matrixScalarCenterEquiv n hn).symm u) = u.val := by
  simpa only [matrixScalarCenterEquiv_apply] using
    congrArg Subtype.val ((matrixScalarCenterEquiv n hn).apply_symm_apply u)

/-- The actual projective commutators give an actual unit-scalar character.
Its homomorphism law is derived from centrality, not supplied. -/
noncomputable def matrixProjectiveCharacter {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) : G →* ℂˣ :=
  (matrixScalarCenterEquiv n hn).symm.toMonoidHom.comp (centralCommutatorHom ρ (ρ g) hc)

theorem matrixProjectiveCharacter_spec {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) (h : G) :
    GeneralLinearGroup.scalar (Fin n) (matrixProjectiveCharacter hn ρ g hc h) = ⁅ρ h, ρ g⁆ :=
  matrixScalarCenterEquiv_symm_spec n hn (centralCommutatorHom ρ (ρ g) hc h)

/-- Taking the determinant of the actual commutator forces every character
value to have order dividing the actual ambient dimension. -/
theorem matrixProjectiveCharacter_pow_eq_one {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) (h : G) :
    matrixProjectiveCharacter hn ρ g hc h ^ n = 1 := by
  have hd := congrArg GeneralLinearGroup.det (matrixProjectiveCharacter_spec hn ρ g hc h)
  have hcomm : ⁅GeneralLinearGroup.det (ρ h), GeneralLinearGroup.det (ρ g)⁆ = 1 :=
    (Commute.all _ _).commutator_eq
  simpa only [GeneralLinearGroup.det_scalar, map_commutatorElement, Fintype.card_fin, hcomm] using hd

theorem matrixProjectiveCharacter_finiteOrder {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) (h : G) :
    IsOfFinOrder (matrixProjectiveCharacter hn ρ g hc h) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, matrixProjectiveCharacter_pow_eq_one hn ρ g hc h⟩

/-- The actual character range embeds into the actual roots of unity of
order dividing the ambient dimension. No finite-generation input is needed. -/
def matrixProjectiveCharacterRangeEmbedding {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) :
    (matrixProjectiveCharacter hn ρ g hc).range ↪ rootsOfUnity n ℂ where
  toFun u := ⟨u.val, (mem_rootsOfUnity n u.val).mpr (by
    obtain ⟨h, hh⟩ := u.property
    rw [← hh]
    exact matrixProjectiveCharacter_pow_eq_one hn ρ g hc h)⟩
  inj' u v h := Subtype.ext (congrArg (fun x : rootsOfUnity n ℂ => (x : ℂˣ)) h)

theorem matrixProjectiveCharacter_range_finite {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) :
    Finite (matrixProjectiveCharacter hn ρ g hc).range := by
  have : NeZero n := ⟨hn.ne'⟩
  exact Finite.of_injective (matrixProjectiveCharacterRangeEmbedding hn ρ g hc)
    (matrixProjectiveCharacterRangeEmbedding hn ρ g hc).injective

/-- The actual finite character image yields one actual finite-index kernel. -/
theorem matrixProjectiveCharacter_ker_finiteIndex {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) :
    (matrixProjectiveCharacter hn ρ g hc).ker.FiniteIndex := by
  have := matrixProjectiveCharacter_range_finite hn ρ g hc
  exact Subgroup.finiteIndex_ker _

/-- The same actual roots embedding bounds the kernel index by the dimension. -/
theorem matrixProjectiveCharacter_ker_index_le {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ)) :
    (matrixProjectiveCharacter hn ρ g hc).ker.index ≤ n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Subgroup.index_ker]
  exact (Nat.card_le_card_of_injective (matrixProjectiveCharacterRangeEmbedding hn ρ g hc)
    (matrixProjectiveCharacterRangeEmbedding hn ρ g hc).injective).trans (card_rootsOfUnity ℂ n)

/-- On that actual kernel the selected matrix commutes exactly with every
acting matrix. The projective ambiguity has been removed internally. -/
theorem matrixProjectiveCharacter_ker_commute {n : ℕ} (hn : 0 < n)
    (ρ : G →* GeneralLinearGroup (Fin n) ℂ) (g : G)
    (hc : ∀ h, ⁅ρ h, ρ g⁆ ∈ Subgroup.center (GeneralLinearGroup (Fin n) ℂ))
    (h : G) (hh : h ∈ (matrixProjectiveCharacter hn ρ g hc).ker) : Commute (ρ h) (ρ g) := by
  apply commutatorElement_eq_one_iff_commute.mp
  have hs := matrixProjectiveCharacter_spec hn ρ g hc h
  change matrixProjectiveCharacter hn ρ g hc h = 1 at hh
  rw [hh, map_one] at hs
  exact hs.symm

end Vtlean.Finitary
