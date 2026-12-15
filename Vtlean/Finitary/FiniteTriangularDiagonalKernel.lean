import Vtlean.Finitary.TriangularDiagonalCharacters
import Vtlean.Finitary.FiniteCharacterKernel

/-! # Finite-order diagonal entries yield an actual finite-index lowered flag -/

namespace Vtlean.Finitary

open Matrix

variable {G : Type*} [Group G]

/-- Finite order of the literal matrix entry is equivalent to finite order
of its actual diagonal scalar unit. -/
theorem triangularDiagonalUnit_finiteOrder_iff (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) (g : G) (j : Fin n) :
    IsOfFinOrder (triangularDiagonalUnit R ρ htri g j) ↔
      IsOfFinOrder ((ρ g).val j j) := by
  exact (Function.Injective.isOfFinOrder_iff
    (f := Units.coeHom R) Units.val_injective).symm

/-- All actual diagonal characters have finite image when the acting group
is finitely generated and all diagonal entries have finite order. -/
theorem finite_triangularDiagonalHom_range (R : Type*) [CommRing R] {n : ℕ}
    [Group.FG G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular)
    (horder : ∀ g j, IsOfFinOrder ((ρ g).val j j)) :
    Finite (triangularDiagonalHom R ρ htri).range := by
  apply finite_character_range
  intro g
  apply IsOfFinOrder.pi
  intro j
  exact (triangularDiagonalUnit_finiteOrder_iff R ρ htri g j).mpr (horder g j)

/-- The actual diagonal kernel has finite index; its flag was already
constructed directly from the actual unitriangular matrices. -/
theorem finiteIndex_triangularDiagonalHom_ker (R : Type*) [CommRing R] {n : ℕ}
    [Group.FG G] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular)
    (horder : ∀ g j, IsOfFinOrder ((ρ g).val j j)) :
    (triangularDiagonalHom R ρ htri).ker.FiniteIndex := by
  have := finite_triangularDiagonalHom_range R ρ htri horder
  exact Subgroup.finiteIndex_ker _

/-- Checking finite order on an actual finite generating set suffices for
the same single actual diagonal kernel to have finite index. -/
theorem finiteIndex_triangularDiagonalHom_ker_of_generators
    (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (horder : ∀ g ∈ S, ∀ j, IsOfFinOrder ((ρ g).val j j)) :
    (triangularDiagonalHom R ρ htri).ker.FiniteIndex := by
  apply finiteIndex_character_ker_of_generators _ S hgen
  intro g hg
  apply IsOfFinOrder.pi
  intro j
  exact (triangularDiagonalUnit_finiteOrder_iff R ρ htri g j).mpr (horder g hg j)

/-- The same generator-only check supplies finite order of every diagonal
entry of every actual group element. -/
theorem triangular_diagonal_finiteOrder_of_generators
    (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) (S : Set G)
    (hgen : Subgroup.closure S = ⊤)
    (horder : ∀ g ∈ S, ∀ j, IsOfFinOrder ((ρ g).val j j)) :
    ∀ g j, IsOfFinOrder ((ρ g).val j j) := by
  have hchar : ∀ g, IsOfFinOrder (triangularDiagonalHom R ρ htri g) := by
    apply character_finiteOrder_of_generators _ S hgen
    intro g hg
    exact IsOfFinOrder.pi (fun j =>
      (triangularDiagonalUnit_finiteOrder_iff R ρ htri g j).mpr (horder g hg j))
  intro g j
  exact (triangularDiagonalUnit_finiteOrder_iff R ρ htri g j).mp ((hchar g).apply j)

/-- When a finite-index acting subgroup is triangular with finite-order
diagonal entries, its actual diagonal kernel gives a finite-index subgroup
of the original group with a common complete lowered flag. -/
theorem exists_finiteIndex_unipotent_flag_of_triangular
    (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (K : Subgroup G)
    [K.FiniteIndex] [Group.FG K]
    (htri : ∀ g ∈ K, (ρ g).val.IsUpperTriangular)
    (horder : ∀ g ∈ K, ∀ j, IsOfFinOrder ((ρ g).val j j)) :
    ∃ L : Subgroup G, L ≤ K ∧ L.FiniteIndex ∧ HasUnipotentMatrixFlag R ρ L := by
  let ρK := ρ.comp K.subtype
  have htriK : ∀ g : K, (ρK g).val.IsUpperTriangular := fun g => htri g g.property
  let J := (triangularDiagonalHom R ρK htriK).ker
  have hJ : J.FiniteIndex :=
    finiteIndex_triangularDiagonalHom_ker R ρK htriK (fun g => horder g g.property)
  have hL : (J.map K.subtype).FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype (K := J)]
    exact mul_ne_zero hJ.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  refine ⟨J.map K.subtype, ?_, hL, ?_⟩
  · rintro g ⟨k, _, rfl⟩
    exact k.property
  · apply hasUnipotentMatrixFlag_of_unitriangular R
    · rintro g ⟨k, _, rfl⟩
      exact htri k k.property
    · rintro g ⟨k, hk, rfl⟩
      exact (mem_triangularDiagonalHom_ker_iff R ρK htriK k).mp hk

end Vtlean.Finitary
