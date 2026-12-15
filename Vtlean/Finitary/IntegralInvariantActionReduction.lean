import Vtlean.Finitary.MatrixImageInvariantReduction
import Mathlib.Algebra.Ring.Int.Units

/-! # The selected actual non-VN action has a genuine invariant-subspace reduction -/

namespace Vtlean.Finitary

open Matrix
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The two literal integral units make their actual group finite. -/
theorem finite_integral_units : Finite ℤˣ := by
  apply Set.finite_univ_iff.mp
  apply ((Set.finite_singleton (-1 : ℤˣ)).insert 1).subset
  intro u _
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using Int.units_eq_one_or u

/-- A literal one-dimensional integral invertible matrix is determined by
its unit determinant, so the actual integral matrix group is finite. -/
theorem finite_integralGL_one : Finite (GeneralLinearGroup (Fin 1) ℤ) := by
  have := finite_integral_units
  apply Finite.of_injective GeneralLinearGroup.det
  intro M N h
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  have hv := congrArg Units.val h
  change M.val.det = N.val.det at hv
  simpa only [Matrix.det_fin_one] using hv

/-- The actual infinite integral matrix image rules out both dimensions
zero and one. This improves the selected positive rank to rank at least two. -/
theorem infinite_integralGL_range_dimension_gt_one {n : ℕ}
    (ρ : G →* GeneralLinearGroup (Fin n) ℤ) [Infinite ρ.range] : 1 < n := by
  by_contra h
  have hn : n ≤ 1 := by omega
  interval_cases n
  · have : Finite (GeneralLinearGroup (Fin 0) ℤ) := inferInstance
    have : Finite ρ.range := inferInstance
    exact not_finite ρ.range
  · have := finite_integralGL_one
    have : Finite ρ.range := inferInstance
    exact not_finite ρ.range

/-- The selected actual just-non-VN action now supplies a nonzero proper
scalar subspace invariant on a constructed actual normal finite-index
acting subgroup. No triangularization or invariant-subspace premise is supplied. -/
theorem IsJustNonVirtuallyNilpotent.exists_integral_action_invariant_reduction
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G) :
    ∃ (A : Subgroup G) (_hA : A.Normal) (_hComm : IsMulCommutative A),
      Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
      Group.IsVirtuallyNilpotent (G ⧸ A) ∧
      ∃ (n : ℕ) (_ : 1 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
        Infinite (integralConjugation A b).range ∧
        IsPolycyclic (integralConjugation A b).range ∧
        Group.IsVirtuallyNilpotent (integralConjugation A b).range ∧
        ∃ (K : Subgroup G) (W : Submodule ℂ (Fin n → ℂ)), K.Normal ∧ K.FiniteIndex ∧
          W ≠ ⊥ ∧ W ≠ ⊤ ∧ Module.finrank ℂ W < n ∧
          ∀ g ∈ K, ∀ v ∈ W, (scalarIntegralConjugation ℂ A b g).val *ᵥ v ∈ W := by
  obtain ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, _, b, hImage, hPC, hVN⟩ :=
    h.exists_integral_matrix_action_reduction hpoly
  have := hA
  have := hComm
  have := hImage
  have hn := infinite_integralGL_range_dimension_gt_one (integralConjugation A b)
  exact ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPC, hVN,
    integral_vn_image_exists_finiteIndex_proper_invariant_subspace hn A b hVN⟩

/-- The original VP-but-non-VN input retains its actual core and quotient,
and the same actual integral action now has the proved invariant reduction. -/
theorem exists_virtuallyPolycyclic_nonVN_integral_invariant_reduction
    (hpoly : IsVirtuallyPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (P : Subgroup G) (_hP : P.Normal), P.FiniteIndex ∧ IsPolycyclic P ∧
      ∃ (M : Subgroup P) (_hM : M.Normal), IsPolycyclic (P ⧸ M) ∧
        IsJustNonVirtuallyNilpotent (P ⧸ M) ∧
        ∃ (A : Subgroup (P ⧸ M)) (_hA : A.Normal) (_hComm : IsMulCommutative A),
          Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
          Group.IsVirtuallyNilpotent ((P ⧸ M) ⧸ A) ∧
          ∃ (n : ℕ) (_ : 1 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
            Infinite (integralConjugation A b).range ∧
            IsPolycyclic (integralConjugation A b).range ∧
            Group.IsVirtuallyNilpotent (integralConjugation A b).range ∧
            ∃ (K : Subgroup (P ⧸ M)) (W : Submodule ℂ (Fin n → ℂ)), K.Normal ∧ K.FiniteIndex ∧
              W ≠ ⊥ ∧ W ≠ ⊤ ∧ Module.finrank ℂ W < n ∧
              ∀ g ∈ K, ∀ v ∈ W, (scalarIntegralConjugation ℂ A b g).val *ᵥ v ∈ W := by
  obtain ⟨P, hP, hindex, hPC, hnon⟩ := hpoly.exists_nonVN_normal_core hG
  obtain ⟨M, hM, hPCQ, hQ⟩ := exists_polycyclic_justNonVirtuallyNilpotent_quotient hPC hnon
  exact ⟨P, hP, hindex, hPC, M, hM, hPCQ, hQ, hQ.exists_integral_action_invariant_reduction hPCQ⟩

end Vtlean.Finitary
