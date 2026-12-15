import Vtlean.Finitary.JustNonVirtuallyNilpotent
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Removing torsion from the actual abelian normal subgroup -/

namespace Vtlean.Finitary

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- Finite-order elements of an abelian group form a characteristic subgroup. -/
theorem torsion_characteristic {A : Type*} [CommGroup A] :
    (CommGroup.torsion A).Characteristic :=
  ⟨fun e => e.comap_torsion⟩

/-- Subgroup finite generation in a polycyclic abelian group makes its
actual torsion subgroup finite. -/
theorem finite_torsion_of_polycyclic {A : Type*} [CommGroup A]
    (hpoly : IsPolycyclic A) : Finite (CommGroup.torsion A) := by
  have : Group.FG (CommGroup.torsion A) :=
    (Group.fg_iff_subgroup_fg _).mpr (hpoly.virtuallyPolycyclic.subgroup_fg _)
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  exact (Function.Injective.isOfFinOrder_iff
    (f := (CommGroup.torsion A).subtype) Subtype.val_injective).mp x.property

/-- The ambient image of the torsion subgroup is a finite normal subgroup. -/
theorem finite_normal_torsion_image (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (hpoly : IsPolycyclic A) :
    Finite ((CommGroup.torsion A).map A.subtype) ∧
      ((CommGroup.torsion A).map A.subtype).Normal := by
  have := torsion_characteristic (A := A)
  have := finite_torsion_of_polycyclic hpoly
  exact ⟨Finite.of_surjective _ (A.subtype.subgroupMap_surjective _), inferInstance⟩

/-- In a polycyclic just-non-VN group every abelian normal subgroup is
torsion-free: its finite characteristic torsion image must be trivial. -/
theorem IsJustNonVirtuallyNilpotent.torsion_free_abelian_normal
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] : IsMulTorsionFree A := by
  have hpolyA := IsPolycyclic.of_injective A.subtype Subtype.val_injective hpoly
  obtain ⟨hfinite, hnormal⟩ := finite_normal_torsion_image A hpolyA
  have := hfinite
  have := hnormal
  have hmap := h.finite_normal_eq_bot ((CommGroup.torsion A).map A.subtype)
  apply CommGroup.isMulTorsionFree_iff_torsion_eq_bot.mpr
  apply bot_unique
  have hle := (Subgroup.map_eq_bot_iff _).mp hmap
  rw [(MonoidHom.ker_eq_bot_iff A.subtype).mpr Subtype.val_injective] at hle
  exact hle

/-- Strengthen the selected abelian subgroup without changing its quotient
or its actual infinite conjugation image. -/
theorem IsJustNonVirtuallyNilpotent.exists_infinite_torsionFree_abelian_normal
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G) :
    ∃ (A : Subgroup G) (_hA : A.Normal), Infinite A ∧ IsMulCommutative A ∧
      Group.FG A ∧ IsMulTorsionFree A ∧ Group.IsVirtuallyNilpotent (G ⧸ A) ∧
      Infinite (MulAut.conjNormal : G →* MulAut A).range := by
  obtain ⟨A, hA, hInfinite, hComm, hFG, hQuot, hAction⟩ :=
    h.exists_infinite_abelian_normal hpoly
  have := hA
  have := hComm
  exact ⟨A, hA, hInfinite, hComm, hFG,
    h.torsion_free_abelian_normal hpoly A, hQuot, hAction⟩

/-- Actual non-VN polycyclic input supplies the same subgroup with trivial torsion. -/
theorem exists_polycyclic_nonVN_torsionFree_abelian_action_reduction
    (hpoly : IsPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (M : Subgroup G) (_hM : M.Normal), IsPolycyclic (G ⧸ M) ∧
      IsJustNonVirtuallyNilpotent (G ⧸ M) ∧
      ∃ (A : Subgroup (G ⧸ M)) (_hA : A.Normal), Infinite A ∧ IsMulCommutative A ∧
        Group.FG A ∧ IsMulTorsionFree A ∧ Group.IsVirtuallyNilpotent ((G ⧸ M) ⧸ A) ∧
        Infinite (MulAut.conjNormal : (G ⧸ M) →* MulAut A).range := by
  obtain ⟨M, hM, hpolyQ, hQ⟩ := exists_polycyclic_justNonVirtuallyNilpotent_quotient hpoly hG
  exact ⟨M, hM, hpolyQ, hQ, hQ.exists_infinite_torsionFree_abelian_normal hpolyQ⟩

/-- The full VP-but-non-VN input yields an actual torsion-free abelian action
after the proved normal-core and just-non-VN quotient constructions. -/
theorem exists_virtuallyPolycyclic_nonVN_torsionFree_abelian_action_reduction
    (hpoly : IsVirtuallyPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (P : Subgroup G) (_hP : P.Normal), P.FiniteIndex ∧ IsPolycyclic P ∧
      ∃ (M : Subgroup P) (_hM : M.Normal), IsPolycyclic (P ⧸ M) ∧
        IsJustNonVirtuallyNilpotent (P ⧸ M) ∧
        ∃ (A : Subgroup (P ⧸ M)) (_hA : A.Normal),
          Infinite A ∧ IsMulCommutative A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
          Group.IsVirtuallyNilpotent ((P ⧸ M) ⧸ A) ∧
          Infinite (MulAut.conjNormal : (P ⧸ M) →* MulAut A).range := by
  obtain ⟨P, hPnormal, hPindex, hPpoly, hPnon⟩ := hpoly.exists_nonVN_normal_core hG
  exact ⟨P, hPnormal, hPindex, hPpoly,
    exists_polycyclic_nonVN_torsionFree_abelian_action_reduction hPpoly hPnon⟩

end Vtlean.Finitary
