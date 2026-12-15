import Vtlean.Finitary.HypercentralKernelExtension
import Vtlean.Finitary.IntegralAbelianConjugation

/-! # Lowered conjugation flags force virtual nilpotence -/

namespace Vtlean.Finitary

open scoped IsMulCommutative commutatorElement

variable {G : Type*} [Group G]

/-- An actual integral submodule of an abelian normal subgroup, viewed as
an actual subgroup of the ambient group. -/
def abelianSubmoduleSubgroup (A : Subgroup G) [IsMulCommutative A]
    (L : Submodule ℤ (Additive A)) : Subgroup G :=
  L.toAddSubgroup.toSubgroup'.map A.subtype

/-- Membership is the literal image of the selected additive submodule. -/
theorem mem_abelianSubmoduleSubgroup (A : Subgroup G) [IsMulCommutative A]
    (L : Submodule ℤ (Additive A)) (g : G) :
    g ∈ abelianSubmoduleSubgroup A L ↔
      ∃ a : A, Additive.ofMul a ∈ L ∧ (a : G) = g := Iff.rfl

theorem abelianSubmoduleSubgroup_bot (A : Subgroup G) [IsMulCommutative A] :
    abelianSubmoduleSubgroup A ⊥ = ⊥ := by
  simp [abelianSubmoduleSubgroup]

theorem abelianSubmoduleSubgroup_top (A : Subgroup G) [IsMulCommutative A] :
    abelianSubmoduleSubgroup A ⊤ = A := by
  simp only [abelianSubmoduleSubgroup, Submodule.top_toAddSubgroup, OrderIso.map_top]
  rw [← MonoidHom.range_eq_map, Subgroup.subtype_range]

/-- The actual linear conjugation difference is the actual ambient commutator. -/
theorem coe_abelianConjugation_difference (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (g : G) (x : Additive A) :
    ((Additive.toMul (abelianConjugationLinear A g x - x) : A) : G) =
      ⁅g, ((Additive.toMul x : A) : G)⁆ := by
  rw [sub_eq_add_neg]
  change ((MulAut.conjNormal g) (Additive.toMul x) : G) *
    ((Additive.toMul x : A) : G)⁻¹ = _
  rw [MulAut.conjNormal_apply]
  rfl

/-- A lowered linear difference supplies membership of the actual commutator
in the subgroup cut out by the lower submodule. -/
theorem commutator_mem_abelianSubmoduleSubgroup_of_difference (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (L : Submodule ℤ (Additive A)) (g : G) (a : A)
    (h : abelianConjugationLinear A g (Additive.ofMul a) - Additive.ofMul a ∈ L) :
    ⁅g, (a : G)⁆ ∈ abelianSubmoduleSubgroup A L :=
  ⟨Additive.toMul (abelianConjugationLinear A g (Additive.ofMul a) - Additive.ofMul a),
    h, coe_abelianConjugation_difference A g (Additive.ofMul a)⟩

/-- A finite complete flag lowered by conjugation has upper-central depth
at most its index after restriction to the actual acting subgroup.
Monotonicity of the flag is not needed for this implication. -/
theorem conjugation_flag_comap_le_upperCentralSeries (A K : Subgroup G) [A.Normal]
    [IsMulCommutative A] (m : ℕ) (L : ℕ → Submodule ℤ (Additive A))
    (hzero : L 0 = ⊥)
    (hstep : ∀ i < m, ∀ g ∈ K, ∀ x ∈ L (i + 1), abelianConjugationLinear A g x - x ∈ L i)
    (i : ℕ) : i ≤ m →
    (abelianSubmoduleSubgroup A (L i)).comap K.subtype ≤ Subgroup.upperCentralSeries K i := by
  induction i with
  | zero =>
    intro _
    rw [hzero, abelianSubmoduleSubgroup_bot, MonoidHom.comap_bot,
      (MonoidHom.ker_eq_bot_iff K.subtype).mpr Subtype.val_injective,
      Subgroup.upperCentralSeries_zero]
  | succ i ih =>
    intro hi x hx
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih (Nat.le_of_succ_le hi)
    change ⁅(x : G), (y : G)⁆ ∈ abelianSubmoduleSubgroup A (L i)
    obtain ⟨a, ha, hav⟩ := (mem_abelianSubmoduleSubgroup A (L (i + 1)) x.val).mp hx
    rw [← hav]
    have hc := commutator_mem_abelianSubmoduleSubgroup_of_difference A (L i) y.val a
      (hstep i (Nat.lt_of_succ_le hi) y.val y.property (Additive.ofMul a) ha)
    simpa only [commutatorElement_inv] using
      (abelianSubmoduleSubgroup A (L i)).inv_mem hc

/-- A complete lowered flag puts the actual kernel of the restricted
quotient map in a bounded upper-central term. -/
theorem quotient_kernel_le_upperCentralSeries_of_conjugation_flag (A K : Subgroup G) [A.Normal]
    [IsMulCommutative A] (m : ℕ) (L : ℕ → Submodule ℤ (Additive A))
    (hzero : L 0 = ⊥) (hend : L m = ⊤)
    (hstep : ∀ i < m, ∀ g ∈ K, ∀ x ∈ L (i + 1), abelianConjugationLinear A g x - x ∈ L i) :
    ((QuotientGroup.mk' A).comp K.subtype).ker ≤ Subgroup.upperCentralSeries K m := by
  have h := conjugation_flag_comap_le_upperCentralSeries A K m L hzero hstep m le_rfl
  rw [hend, abelianSubmoduleSubgroup_top] at h
  intro x hx
  apply h
  exact (QuotientGroup.eq_one_iff x.val).mp hx

/-- An actual nilpotent quotient and complete lowered flag give nilpotence
of the acting subgroup, with an explicit additive class bound. -/
theorem nilpotencyClass_le_of_conjugation_flag (A K : Subgroup G) [A.Normal]
    [IsMulCommutative A] [Group.IsNilpotent (G ⧸ A)]
    (m : ℕ) (L : ℕ → Submodule ℤ (Additive A))
    (hzero : L 0 = ⊥) (hend : L m = ⊤)
    (hstep : ∀ i < m, ∀ g ∈ K, ∀ x ∈ L (i + 1), abelianConjugationLinear A g x - x ∈ L i) :
    Group.IsNilpotent K ∧ Group.nilpotencyClass K ≤ Group.nilpotencyClass (G ⧸ A) + m := by
  have hker := quotient_kernel_le_upperCentralSeries_of_conjugation_flag A K m L hzero hend hstep
  exact ⟨nilpotent_of_hypercentral_kernel _ m hker,
    nilpotencyClass_le_of_hypercentral_kernel _ m hker⟩

/-- A VN quotient and complete flag lowered by a finite-index subgroup
force the original group to be VN. No finite-generation or freeness premise is required. -/
theorem isVirtuallyNilpotent_of_conjugation_flag (A K : Subgroup G) [A.Normal]
    [IsMulCommutative A] [K.FiniteIndex] (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (m : ℕ) (L : ℕ → Submodule ℤ (Additive A))
    (hzero : L 0 = ⊥) (hend : L m = ⊤)
    (hstep : ∀ i < m, ∀ g ∈ K, ∀ x ∈ L (i + 1), abelianConjugationLinear A g x - x ∈ L i) :
    Group.IsVirtuallyNilpotent G := by
  apply isVirtuallyNilpotent_of_finiteIndex K
  exact isVirtuallyNilpotent_of_hypercentral_kernel ((QuotientGroup.mk' A).comp K.subtype) m
    (quotient_kernel_le_upperCentralSeries_of_conjugation_flag A K m L hzero hend hstep) hQuot

/-- The actual non-VN condition rules out every complete lowered flag for
every actual finite-index acting subgroup. -/
theorem nonVN_no_conjugation_flag (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] (hnon : ¬ Group.IsVirtuallyNilpotent G)
    (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A)) :
    ¬ ∃ (m : ℕ) (L : ℕ → Submodule ℤ (Additive A)), L 0 = ⊥ ∧ L m = ⊤ ∧
      ∀ i < m, ∀ g ∈ K, ∀ x ∈ L (i + 1), abelianConjugationLinear A g x - x ∈ L i := by
  rintro ⟨m, L, hzero, hend, hstep⟩
  exact hnon (isVirtuallyNilpotent_of_conjugation_flag A K hQuot m L hzero hend hstep)

end Vtlean.Finitary
