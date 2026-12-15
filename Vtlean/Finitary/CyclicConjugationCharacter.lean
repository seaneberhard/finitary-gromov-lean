import Vtlean.Finitary.ExpandingLatticeFunctional

/-! # Actual cyclic conjugation and its expanding scalar character -/

namespace Vtlean.Finitary

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The derived scalar character also intertwines the actual inverse
conjugation, with the reciprocal scalar. -/
theorem conjugation_character_inv (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (g : G) (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : ν ≠ 0)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x) (x : Additive A) :
    ψ (abelianConjugationLinear A g⁻¹ x) = ν⁻¹ * ψ x := by
  have hid : abelianConjugationLinear A g (abelianConjugationLinear A g⁻¹ x) = x := by
    change (abelianConjugationLinear A g * abelianConjugationLinear A g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have h := hψ (abelianConjugationLinear A g⁻¹ x)
  rw [hid] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hν, one_mul]

/-- The scalar character identity holds for every actual nonnegative power. -/
theorem conjugation_character_pow (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (g : G) (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x) (n : ℕ) (x : Additive A) :
    ψ (abelianConjugationLinear A (g ^ n) x) = ν ^ n * ψ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul]
    change ψ (abelianConjugationLinear A g (abelianConjugationLinear A (g ^ n) x)) = _
    rw [hψ, ih, pow_succ', mul_assoc]

/-- Every integer power acts by the same actual scalar character. -/
theorem conjugation_character_zpow (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (g : G) (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : ν ≠ 0)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x) (k : ℤ) (x : Additive A) :
    ψ (abelianConjugationLinear A (g ^ k) x) = ν ^ k * ψ x := by
  cases k with
  | ofNat n =>
    change ψ (abelianConjugationLinear A (g ^ (n : ℤ)) x) = ν ^ (n : ℤ) * ψ x
    simpa only [zpow_natCast] using conjugation_character_pow A g ψ ν hψ n x
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
    exact conjugation_character_pow A g⁻¹ ψ ν⁻¹
      (conjugation_character_inv A g ψ ν hν hψ) (n + 1) x

/-- An element of the actual abelian normal subgroup conjugates it trivially. -/
theorem abelianConjugationLinear_of_mem (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (g : G) (hg : g ∈ A) (x : Additive A) : abelianConjugationLinear A g x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change ((Additive.toMul (abelianConjugationLinear A g
    (Additive.ofMul (Additive.toMul x))) : A) : G) = ((Additive.toMul x : A) : G)
  rw [abelianConjugationLinear_apply]
  have hcomm : g * ((Additive.toMul x : A) : G) = ((Additive.toMul x : A) : G) * g :=
    congrArg Subtype.val (mul_comm (⟨g, hg⟩ : A) (Additive.toMul x))
  rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]

/-- Expansion forces the actual cyclic factor to intersect the actual
abelian normal subgroup trivially, using the derived nonzero lattice image. -/
theorem expanding_zpow_mem_abelian_iff (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (g : G) (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : 1 < ‖ν‖)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x)
    (x : Additive A) (hx : ψ x ≠ 0) (k : ℤ) : g ^ k ∈ A ↔ k = 0 := by
  constructor
  · intro hk
    have hνzero : ν ≠ 0 := by intro h; norm_num [h] at hν
    have h := conjugation_character_zpow A g ψ ν hνzero hψ k x
    rw [abelianConjugationLinear_of_mem A _ hk] at h
    have hpow : ν ^ k = 1 := (mul_right_cancel₀ hx) (by simpa using h.symm)
    have hnorm := congrArg norm hpow
    rw [norm_zpow, norm_one] at hnorm
    exact (zpow_eq_one_iff_right₀ (norm_nonneg ν) (ne_of_gt hν)).mp hnorm
  · rintro rfl
    simp

end Vtlean.Finitary
