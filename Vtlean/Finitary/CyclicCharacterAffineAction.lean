import Vtlean.Finitary.CyclicAbelianSemidirect
import Vtlean.Finitary.AffineContractionPingPong
import Mathlib.Analysis.Normed.Operator.Mul

/-! # Actual affine action of the cyclic semidirect product -/

namespace Vtlean.Finitary

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The derived lattice character gives an actual affine group action.
The abelian factor translates, while the cyclic factor multiplies by its
actual scalar character. -/
@[instance_reducible]
noncomputable def cyclicCharacterMulAction (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (g : G) (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : ν ≠ 0)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x) :
    MulAction (CyclicAbelianSemidirect A g) ℂ where
  smul s z := ψ (Additive.ofMul s.left) + ν ^ s.right.toAdd * z
  one_smul z := by
    change ψ 0 + ν ^ (0 : ℤ) * z = z
    simp
  mul_smul s t z := by
    change ψ (Additive.ofMul (s.left * cyclicAbelianAction A g s.right t.left)) +
      ν ^ (s.right.toAdd + t.right.toAdd) * z =
      ψ (Additive.ofMul s.left) + ν ^ s.right.toAdd *
        (ψ (Additive.ofMul t.left) + ν ^ t.right.toAdd * z)
    change ψ (Additive.ofMul s.left + Additive.ofMul (cyclicAbelianAction A g s.right t.left)) +
      ν ^ (s.right.toAdd + t.right.toAdd) * z = _
    rw [map_add]
    have hc : ψ (Additive.ofMul (cyclicAbelianAction A g s.right t.left)) =
        ν ^ s.right.toAdd * ψ (Additive.ofMul t.left) := by
      exact conjugation_character_zpow A g ψ ν hν hψ _ _
    rw [hc, zpow_add₀ hν]
    ring

/-- The contracting inverse scalar is an actual continuous real-linear
operator on the complex plane. -/
noncomputable def complexInverseScalarOperator (ν : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.lsmul ℝ ℂ ν⁻¹

theorem complexInverseScalarOperator_apply (ν z : ℂ) :
    complexInverseScalarOperator ν z = ν⁻¹ * z := rfl

theorem complexInverseScalarOperator_norm_lt_one (ν : ℂ) (hν : 1 < ‖ν‖) :
    ‖complexInverseScalarOperator ν‖ < 1 := by
  rw [complexInverseScalarOperator, ContinuousLinearMap.opNorm_lsmul_apply, norm_inv]
  exact inv_lt_one_of_one_lt₀ hν

/-- The actual inverse cyclic element acts by the constructed contraction,
and an actual nonzero lattice vector acts by its derived translation. Thus
the existing geometric theorem supplies an actual binary pair in the semidirect product. -/
theorem exists_binaryWordsInjective_cyclicCharacter (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (g : G) (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : 1 < ‖ν‖)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x)
    (x : Additive A) (hx : ψ x ≠ 0) :
    ∃ n : ℕ, BinaryWordsInjective
      ((SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ)) : CyclicAbelianSemidirect A g) ^ n)
      (SemidirectProduct.inl (Additive.toMul x) *
        (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ)) : CyclicAbelianSemidirect A g) ^ n) := by
  have hνzero : ν ≠ 0 := by intro h; norm_num [h] at hν
  let := cyclicCharacterMulAction A g ψ ν hνzero hψ
  apply exists_binaryWordsInjective_of_contraction_translation (complexInverseScalarOperator ν)
    (complexInverseScalarOperator_norm_lt_one ν hν) hx
  · intro z
    change ψ 0 + ν ^ (-1 : ℤ) * z = complexInverseScalarOperator ν z
    simp [complexInverseScalarOperator_apply]
  · intro z
    change ψ x + ν ^ (0 : ℤ) * z = z + ψ x
    simp [add_comm]

/-- The actual embedded binary pair gives a witness in the actual original
group. This is the growth bridge from expansion, not an assumed free-semigroup premise. -/
theorem exists_binaryWordsInjective_expanding_conjugation_pair
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (g : G)
    (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : 1 < ‖ν‖)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x)
    (x : Additive A) (hx : ψ x ≠ 0) :
    ∃ n : ℕ, BinaryWordsInjective ((g⁻¹) ^ n)
      (((Additive.toMul x : A) : G) * (g⁻¹) ^ n) := by
  obtain ⟨n, hfree⟩ := exists_binaryWordsInjective_cyclicCharacter A g ψ ν hν hψ x hx
  let f := cyclicSemidirectToGroup A g
  have hc : f (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ))) = g⁻¹ := by
    change 1 * g ^ (-1 : ℤ) = g⁻¹
    simp only [one_mul, zpow_neg_one]
  have ht : f (SemidirectProduct.inl (Additive.toMul x)) = ((Additive.toMul x : A) : G) := by
    change ((Additive.toMul x : A) : G) * g ^ (0 : ℤ) = _
    simp only [zpow_zero, mul_one]
  refine ⟨n, ?_⟩
  simpa only [map_mul, map_pow, hc, ht] using
    hfree.map f (cyclicSemidirectToGroup_injective A g ψ ν hν hψ x hx)

/-- Existence of a binary pair in the original group, with all affine data
constructed from literal conjugation. -/
theorem exists_binaryWordsInjective_of_expanding_lattice_character
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (g : G)
    (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : 1 < ‖ν‖)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x)
    (x : Additive A) (hx : ψ x ≠ 0) : ∃ a b : G, BinaryWordsInjective a b := by
  obtain ⟨n, hfree⟩ := exists_binaryWordsInjective_expanding_conjugation_pair A g ψ ν hν hψ x hx
  exact ⟨_, _, hfree⟩

end Vtlean.Finitary
