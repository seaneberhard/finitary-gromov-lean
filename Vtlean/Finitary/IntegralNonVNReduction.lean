import Vtlean.Finitary.IntegralAbelianConjugation

/-! # Actual integral matrix images from the non-VN reduction -/

namespace Vtlean.Finitary

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- An abelian normal subgroup acts trivially on itself by conjugation. -/
theorem abelian_normal_le_conjugation_ker (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] : A ≤ (MulAut.conjNormal : G →* MulAut A).ker := by
  intro a ha
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  change a * (x : G) * a⁻¹ = x
  have hcomm : a * (x : G) = (x : G) * a :=
    congrArg Subtype.val (mul_comm (⟨a, ha⟩ : A) x)
  rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]

/-- The same actual normal subgroup lies in the integral representation's kernel. -/
theorem abelian_normal_le_integralConjugation_ker {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    A ≤ (integralConjugation A b).ker := by
  rw [integralConjugation_ker]
  exact abelian_normal_le_conjugation_ker A

/-- The integral representation descends to the actual quotient by the abelian subgroup. -/
noncomputable def quotientIntegralConjugation {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    (G ⧸ A) →* Matrix.GeneralLinearGroup (Fin n) ℤ :=
  QuotientGroup.lift A (integralConjugation A b) (abelian_normal_le_integralConjugation_ker A b)

/-- Descending to the quotient preserves the original representation exactly. -/
theorem quotientIntegralConjugation_comp_mk {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    (quotientIntegralConjugation A b).comp (QuotientGroup.mk' A) = integralConjugation A b := rfl

/-- The descended representation has exactly the same actual matrix image. -/
theorem quotientIntegralConjugation_range {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    (quotientIntegralConjugation A b).range = (integralConjugation A b).range := by
  ext y
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
    exact ⟨g, hq⟩
  · rintro ⟨g, hg⟩
    exact ⟨(QuotientGroup.mk' A) g, hg⟩

/-- A VN quotient makes the actual integral matrix image VN as a surjective image. -/
theorem isVirtuallyNilpotent_integralConjugation_range {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A)) :
    Group.IsVirtuallyNilpotent (integralConjugation A b).range := by
  rw [← quotientIntegralConjugation_range A b]
  exact isVirtuallyNilpotent_of_surjective (quotientIntegralConjugation A b).rangeRestrict
    (quotientIntegralConjugation A b).rangeRestrict_surjective hQuot

/-- Polycyclicity also passes to the same matrix image. -/
theorem isPolycyclic_integralConjugation_range {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hpoly : IsPolycyclic G) : IsPolycyclic (integralConjugation A b).range :=
  IsPolycyclic.of_surjective (integralConjugation A b).rangeRestrict
    (integralConjugation A b).rangeRestrict_surjective hpoly

/-- The selected actual lattice action has an infinite polycyclic VN matrix image. -/
theorem IsJustNonVirtuallyNilpotent.exists_integral_matrix_action_reduction
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G) :
    ∃ (A : Subgroup G) (_hA : A.Normal) (_hComm : IsMulCommutative A),
      Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
      Group.IsVirtuallyNilpotent (G ⧸ A) ∧
      ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
        Infinite (integralConjugation A b).range ∧
        IsPolycyclic (integralConjugation A b).range ∧
        Group.IsVirtuallyNilpotent (integralConjugation A b).range := by
  obtain ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage⟩ :=
    h.exists_infinite_integral_abelian_normal hpoly
  have := hA
  have := hComm
  exact ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage,
    isPolycyclic_integralConjugation_range A b hpoly,
    isVirtuallyNilpotent_integralConjugation_range A b hQuot⟩

/-- Actual non-VN polycyclic input supplies the just-non-VN quotient and
its positive-rank integral conjugation representation. -/
theorem exists_polycyclic_nonVN_integral_matrix_action_reduction
    (hpoly : IsPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (M : Subgroup G) (_hM : M.Normal), IsPolycyclic (G ⧸ M) ∧
      IsJustNonVirtuallyNilpotent (G ⧸ M) ∧
      ∃ (A : Subgroup (G ⧸ M)) (_hA : A.Normal) (_hComm : IsMulCommutative A),
        Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
        Group.IsVirtuallyNilpotent ((G ⧸ M) ⧸ A) ∧
        ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
          Infinite (integralConjugation A b).range ∧
          IsPolycyclic (integralConjugation A b).range ∧
          Group.IsVirtuallyNilpotent (integralConjugation A b).range := by
  obtain ⟨M, hM, hpolyQ, hQ⟩ := exists_polycyclic_justNonVirtuallyNilpotent_quotient hpoly hG
  exact ⟨M, hM, hpolyQ, hQ, hQ.exists_integral_matrix_action_reduction hpolyQ⟩

/-- The full VP-but-non-VN input is reduced to a genuine finite integral
lattice action, including the same selected infinite matrix image. -/
theorem exists_virtuallyPolycyclic_nonVN_integral_matrix_action_reduction
    (hpoly : IsVirtuallyPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (P : Subgroup G) (_hP : P.Normal), P.FiniteIndex ∧ IsPolycyclic P ∧
      ∃ (M : Subgroup P) (_hM : M.Normal), IsPolycyclic (P ⧸ M) ∧
        IsJustNonVirtuallyNilpotent (P ⧸ M) ∧
        ∃ (A : Subgroup (P ⧸ M)) (_hA : A.Normal) (_hComm : IsMulCommutative A),
          Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
          Group.IsVirtuallyNilpotent ((P ⧸ M) ⧸ A) ∧
          ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
            Infinite (integralConjugation A b).range ∧
            IsPolycyclic (integralConjugation A b).range ∧
            Group.IsVirtuallyNilpotent (integralConjugation A b).range := by
  obtain ⟨P, hPnormal, hPindex, hPpoly, hPnon⟩ := hpoly.exists_nonVN_normal_core hG
  exact ⟨P, hPnormal, hPindex, hPpoly,
    exists_polycyclic_nonVN_integral_matrix_action_reduction hPpoly hPnon⟩

end Vtlean.Finitary
