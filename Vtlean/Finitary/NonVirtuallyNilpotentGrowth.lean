import Vtlean.Finitary.WolfExponentialGrowth
import Vtlean.Finitary.ManuscriptAsymptotics

/-! # Unrestricted non-VN manuscript growth, with the proved radius boundary -/

namespace Vtlean.Finitary

universe u

open scoped Pointwise

variable {G : Type u} [Group G]

/-- Genuine Wolf growth and the proved non-VP theorem cover every non-VN group.
All positive error parameters are valid at every radius at least e. -/
theorem manuscript_nonVN_growth_all_positive_parameter (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hnon : ¬ Group.IsVirtuallyNilpotent G) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, Real.exp 1 ≤ R →
      Real.exp (c * (Real.log R) ^ (2 - η)) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  by_cases hpoly : IsVirtuallyPolycyclic G
  · exact wolf_manuscript_logPower_growth S hgen hpoly hnon (2 - η)
  · obtain ⟨c, hc, hgrowth⟩ := manuscript_nonVP_growth_all_positive_parameter.{u} hη
    exact ⟨c, hc, hgrowth S hgen hpoly⟩

/-- For an infinite group, any proved nonnegative log-power estimate starting
at e extends to radius one after decreasing its actual coefficient. -/
theorem manuscript_nonnegative_logPower_extend_to_one [Infinite G]
    (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    (hgrowth : ∀ R : ℝ, Real.exp 1 ≤ R →
      Real.exp (c * (Real.log R) ^ p) ≤ ((manuscriptWordBall S R).card : ℝ)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ R : ℝ, 1 ≤ R →
      Real.exp (c' * (Real.log R) ^ p) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  let c' := min c (Real.log 2)
  have hc' : 0 < c' := lt_min hc (Real.log_pos (by norm_num))
  refine ⟨c', hc', ?_⟩
  intro R hR
  have hRpos : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  by_cases hlarge : Real.exp 1 ≤ R
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (min_le_left c (Real.log 2)) (Real.rpow_nonneg hlog p))).trans (hgrowth R hlarge)
  · have hlogupper : Real.log R ≤ 1 := by
      simpa only [Real.log_exp] using Real.log_le_log hRpos (le_of_not_ge hlarge)
    have hpower : (Real.log R) ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow hlog hlogupper hp
    obtain ⟨hsym, hgen'⟩ := symmetrized_generators S hgen
    have htwoNat : 2 ≤ (wordBall (S ∪ S⁻¹) 1).card :=
      wordBall_card_ge_of_nonexhaustion (S ∪ S⁻¹) hsym hgen'
        (wordBall (S ∪ S⁻¹) 1).exists_notMem
    have htwo : (2 : ℝ) ≤ (manuscriptWordBall S R).card := by
      rw [manuscriptWordBall_eq_wordBall]
      exact_mod_cast htwoNat.trans (Finset.card_le_card
        (wordBall_mono (S ∪ S⁻¹) (Nat.le_floor (n := 1)
          (by simpa only [Nat.cast_one] using hR))))
    calc
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left hpower hc'.le).trans (by
          simpa only [mul_one] using min_le_right c (Real.log 2)))
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ _ := htwo

/-- The non-VN corollary has the literal radius-one interface for every
positive error up to two, exactly the range of nonnegative logarithmic powers. -/
theorem manuscript_nonVN_growth_two_sub (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hnon : ¬ Group.IsVirtuallyNilpotent G) {η : ℝ} (hη : 0 < η) (hηmax : η ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      Real.exp (c * (Real.log R) ^ (2 - η)) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  have : Infinite G := infinite_of_nonVirtuallyNilpotent hnon
  obtain ⟨c, hc, hgrowth⟩ := manuscript_nonVN_growth_all_positive_parameter S hgen hnon hη
  exact manuscript_nonnegative_logPower_extend_to_one S hgen (by linarith) hc hgrowth

/-- The group-dependent coefficient can be replaced by one at sufficiently
large actual radii, for every positive error parameter. -/
theorem manuscript_nonVN_growth_unit_coefficient (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hnon : ¬ Group.IsVirtuallyNilpotent G) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp ((Real.log R) ^ (2 - η)) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  by_cases hpoly : IsVirtuallyPolycyclic G
  · obtain ⟨c, R₁, hc, hR₁, hexp⟩ := wolf_exponential_manuscript_growth S hgen hpoly hnon
    obtain ⟨R₂, _, hpower⟩ := exists_logPower_exponential_threshold hc (2 - η)
    refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), ?_⟩
    intro R hR
    exact (Real.exp_le_exp.mpr (hpower R ((le_max_right _ _).trans hR))).trans
      (hexp R ((le_max_left _ _).trans hR))
  · obtain ⟨R₀, hR₀, hgrowth⟩ := manuscript_nonVP_growth_unit_coefficient.{u} hη
    have hone : (1 : ℝ) ≤ Real.exp 1 := by exact (Real.one_lt_exp_iff.mpr (by norm_num)).le
    exact ⟨R₀, hone.trans hR₀, hgrowth S hgen hpoly⟩

end Vtlean.Finitary
