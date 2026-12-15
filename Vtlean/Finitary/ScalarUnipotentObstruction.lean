import Vtlean.Finitary.AbelianUnipotentExtension
import Vtlean.Finitary.ScalarIntegralConjugation

/-! # Actual non-VN conjugation admits no virtually lowered scalar flag -/

namespace Vtlean.Finitary

open scoped IsMulCommutative
open Matrix

variable {G : Type*} [Group G]

/-- A common complete scalar flag is strictly lowered by every actual
matrix difference on the specified acting subgroup. Only the endpoint and
lowering conditions are needed; requiring an ascending chain is unnecessary. -/
def HasUnipotentMatrixFlag (R : Type*) [CommRing R] {H : Type*} [Group H] {n : ℕ}
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) R) (K : Subgroup H) : Prop :=
  ∃ (m : ℕ) (V : ℕ → Submodule R (Fin n → R)), V 0 = ⊥ ∧ V m = ⊤ ∧
    ∀ i < m, ∀ g ∈ K, ∀ v ∈ V (i + 1), (ρ g).val *ᵥ v - v ∈ V i

/-- Pull a scalar flag back to the actual integral abelian subgroup. -/
noncomputable def scalarFlagPullback (R : Type*) [CommRing R] {n : ℕ} {A : Subgroup G}
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A))
    (V : Submodule R (Fin n → R)) : Submodule ℤ (Additive A) :=
  (V.restrictScalars ℤ).comap (scalarIntegralCoordinates R b)

theorem scalarFlagPullback_bot (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    {A : Subgroup G} [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    scalarFlagPullback R b ⊥ = ⊥ := by
  rw [scalarFlagPullback, Submodule.restrictScalars_bot, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr (scalarIntegralCoordinates_injective R b)

theorem scalarFlagPullback_top (R : Type*) [CommRing R] {n : ℕ}
    {A : Subgroup G} [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    scalarFlagPullback R b ⊤ = ⊤ := by
  simp [scalarFlagPullback]

/-- The actual scalar action identity transfers each lowered flag step
back to the original integral linear conjugation difference. -/
theorem scalarFlagPullback_lowered (R : Type*) [CommRing R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (g : G)
    (V W : Submodule R (Fin n → R))
    (h : ∀ v ∈ V, (scalarIntegralConjugation R A b g).val *ᵥ v - v ∈ W)
    (x : Additive A) (hx : x ∈ scalarFlagPullback R b V) :
    abelianConjugationLinear A g x - x ∈ scalarFlagPullback R b W := by
  have hd := h (scalarIntegralCoordinates R b x) hx
  rw [scalarIntegralConjugation_difference] at hd
  exact hd

/-- A common complete flag for scalar conjugation on a finite-index subgroup
forces the original group VN when the actual abelian quotient is VN. -/
theorem isVirtuallyNilpotent_of_scalar_unipotent_flag (R : Type*) [CommRing R] [CharZero R]
    {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (hflag : HasUnipotentMatrixFlag R (scalarIntegralConjugation R A b) K) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨m, V, hzero, hend, hstep⟩ := hflag
  apply isVirtuallyNilpotent_of_conjugation_flag A K hQuot m
    (fun i => scalarFlagPullback R b (V i))
  · rw [hzero, scalarFlagPullback_bot]
  · rw [hend, scalarFlagPullback_top]
  · intro i hi g hg x hx
    exact scalarFlagPullback_lowered R A b g (V (i + 1)) (V i) (hstep i hi g hg) x hx

/-- Actual failure of VN rules out every common lowered scalar flag on
every actual finite-index subgroup. This is an obstruction, not an assumed spectral alternative. -/
theorem nonVN_no_scalar_unipotent_flag (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (hnon : ¬ Group.IsVirtuallyNilpotent G)
    (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A)) :
    ¬ HasUnipotentMatrixFlag R (scalarIntegralConjugation R A b) K :=
  fun h => hnon (isVirtuallyNilpotent_of_scalar_unipotent_flag R A K b hQuot h)

/-- The same obstruction applies to actual finite-index subgroups of the
actual matrix image. Their preimages in the original group are constructed. -/
theorem nonVN_no_scalar_image_unipotent_flag (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (hnon : ¬ Group.IsVirtuallyNilpotent G)
    (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (U : Subgroup (scalarIntegralConjugation R A b).range) [U.FiniteIndex] :
    ¬ HasUnipotentMatrixFlag R (scalarIntegralConjugation R A b).range.subtype U := by
  rintro ⟨m, V, hzero, hend, hstep⟩
  let K := U.comap (scalarIntegralConjugation R A b).rangeRestrict
  have : K.FiniteIndex := finiteIndex_comap U _
  apply nonVN_no_scalar_unipotent_flag R A K b hnon hQuot
  refine ⟨m, V, hzero, hend, ?_⟩
  intro i hi g hg v hv
  exact hstep i hi ((scalarIntegralConjugation R A b).rangeRestrict g) hg v hv

/-- In a just-non-VN group, each nontrivial abelian normal subgroup's
actual scalar action excludes the virtually lowered-flag alternative. -/
theorem IsJustNonVirtuallyNilpotent.no_scalar_unipotent_flag
    (h : IsJustNonVirtuallyNilpotent G) (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex] (hA : A ≠ ⊥)
    (b : Module.Basis (Fin n) ℤ (Additive A)) :
    ¬ HasUnipotentMatrixFlag R (scalarIntegralConjugation R A b) K :=
  nonVN_no_scalar_unipotent_flag R A K b h.1 (h.2 A hA)

/-- The selected actual lattice action retains its infinite polycyclic VN
image and now has the proved obstruction to every virtually lowered scalar flag. -/
theorem IsJustNonVirtuallyNilpotent.exists_integral_action_no_scalar_unipotent_flag
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G)
    (R : Type*) [CommRing R] [CharZero R] :
    ∃ (A : Subgroup G) (_hA : A.Normal) (_hComm : IsMulCommutative A),
      Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧ Group.IsVirtuallyNilpotent (G ⧸ A) ∧
      ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
        Infinite (integralConjugation A b).range ∧
        IsPolycyclic (integralConjugation A b).range ∧
        Group.IsVirtuallyNilpotent (integralConjugation A b).range ∧
        ∀ (K : Subgroup G) [K.FiniteIndex],
          ¬ HasUnipotentMatrixFlag R (scalarIntegralConjugation R A b) K := by
  obtain ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPC, hVN⟩ :=
    h.exists_integral_matrix_action_reduction hpoly
  have := hA
  have := hComm
  refine ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPC, hVN, ?_⟩
  intro K hK
  exact nonVN_no_scalar_unipotent_flag R A K b h.1 hQuot

/-- The full VP-but-non-VN input supplies an actual selected action whose
virtually lowered scalar-flag alternative is impossible. -/
theorem exists_virtuallyPolycyclic_nonVN_no_scalar_unipotent_flag
    (hpoly : IsVirtuallyPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G)
    (R : Type*) [CommRing R] [CharZero R] :
    ∃ (P : Subgroup G) (_hP : P.Normal), P.FiniteIndex ∧ IsPolycyclic P ∧
      ∃ (M : Subgroup P) (_hM : M.Normal), IsPolycyclic (P ⧸ M) ∧
        IsJustNonVirtuallyNilpotent (P ⧸ M) ∧
        ∃ (A : Subgroup (P ⧸ M)) (_hA : A.Normal) (_hComm : IsMulCommutative A),
          Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
          Group.IsVirtuallyNilpotent ((P ⧸ M) ⧸ A) ∧
          ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
            Infinite (integralConjugation A b).range ∧
            IsPolycyclic (integralConjugation A b).range ∧
            Group.IsVirtuallyNilpotent (integralConjugation A b).range ∧
            ∀ (K : Subgroup (P ⧸ M)) [K.FiniteIndex],
              ¬ HasUnipotentMatrixFlag R (scalarIntegralConjugation R A b) K := by
  obtain ⟨P, hP, hindex, hPC, hnon⟩ := hpoly.exists_nonVN_normal_core hG
  obtain ⟨M, hM, hPCQ, hQ⟩ := exists_polycyclic_justNonVirtuallyNilpotent_quotient hPC hnon
  exact ⟨P, hP, hindex, hPC, M, hM, hPCQ, hQ,
    hQ.exists_integral_action_no_scalar_unipotent_flag hPCQ R⟩

end Vtlean.Finitary
