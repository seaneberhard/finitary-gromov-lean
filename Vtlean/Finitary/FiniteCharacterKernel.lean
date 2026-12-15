import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index

/-! # One actual finite-index kernel kills finitely generated torsion characters -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [CommGroup H]

/-- A homomorphism from a finitely generated group into an abelian group
has finite image if every actual image element has finite order. -/
theorem finite_character_range [Group.FG G] (χ : G →* H)
    (horder : ∀ g, IsOfFinOrder (χ g)) : Finite χ.range := by
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  obtain ⟨g, hg⟩ := x.property
  apply (Function.Injective.isOfFinOrder_iff
    (f := χ.range.subtype) Subtype.val_injective).mp
  change IsOfFinOrder x.val
  rw [← hg]
  exact horder g

/-- The single actual normal kernel kills all these characters at once.
The finite-index conclusion is derived from the actual finite image. -/
theorem finiteIndex_character_ker [Group.FG G] (χ : G →* H)
    (horder : ∀ g, IsOfFinOrder (χ g)) : χ.ker.FiniteIndex := by
  have := finite_character_range χ horder
  exact Subgroup.finiteIndex_ker χ

/-- For an abelian target, finite order need only be checked on a generating
set: its actual torsion subgroup contains the entire image. -/
theorem character_finiteOrder_of_generators (χ : G →* H) (S : Set G)
    (hgen : Subgroup.closure S = ⊤) (horder : ∀ g ∈ S, IsOfFinOrder (χ g)) :
    ∀ g, IsOfFinOrder (χ g) := by
  have hle : Subgroup.closure S ≤ (CommGroup.torsion H).comap χ := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact horder g hg
  rw [hgen] at hle
  intro g
  exact hle (Subgroup.mem_top g)

/-- A finite generating set and its actual finite-order character values
give an actual finite character image, without a prescribed common exponent. -/
theorem finite_character_range_of_generators (χ : G →* H) (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (horder : ∀ g ∈ S, IsOfFinOrder (χ g)) : Finite χ.range := by
  have : Group.FG G := ⟨S, hgen⟩
  exact finite_character_range χ (character_finiteOrder_of_generators χ S hgen horder)

theorem finiteIndex_character_ker_of_generators (χ : G →* H) (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (horder : ∀ g ∈ S, IsOfFinOrder (χ g)) : χ.ker.FiniteIndex := by
  have := finite_character_range_of_generators χ S hgen horder
  exact Subgroup.finiteIndex_ker χ

/-- Infinitude of a finitely generated character image forces an actual
infinite-order value, without any spectral hypothesis. -/
theorem infinite_character_range_has_infiniteOrder [Group.FG G]
    (χ : G →* H) [Infinite χ.range] : ∃ g, ¬ IsOfFinOrder (χ g) := by
  by_contra h
  push Not at h
  have := finite_character_range χ h
  exact not_finite χ.range

end Vtlean.Finitary
