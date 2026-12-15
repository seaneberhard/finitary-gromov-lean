import Vtlean.Finitary.ManuscriptGrowthEndpoints
import Vtlean.Finitary.UniformPowerAbsorption

/-! # Uniform asymptotic growth and diameter in the manuscript metric -/

namespace Vtlean.Finitary

universe u

open scoped Pointwise

/-- With logarithmic radius at least one, every positive error parameter is
valid, including those outside the small-radius `(0,1)` growth family. -/
theorem manuscript_nonVP_growth_all_positive_parameter {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G],
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      (¬ IsVirtuallyPolycyclic G) → ∀ R : ℝ, Real.exp 1 ≤ R →
        Real.exp (b * (Real.log R) ^ (2 - η)) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  obtain ⟨δ, hδ, hδmax, hδη⟩ := exists_inner_growth_parameter hη
  obtain ⟨b, hb, hgrowth⟩ := manuscript_nonVP_growth_two_sub.{u} hδ hδmax
  refine ⟨b, hb, ?_⟩
  intro G _ S hgen hG R hR
  have hlog : 1 ≤ Real.log R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR
  have hRone : 1 ≤ R := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le.trans hR
  have hpower := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hlog (by linarith : 2 - η ≤ 2 - δ)) hb.le
  exact (Real.exp_le_exp.mpr hpower).trans (hgrowth S hgen hG R hRone)

/-- Precise uniform meaning of non-VP growth `exp((log R)^(2-o(1)))`:
the leading coefficient is one past a threshold chosen before the group. -/
theorem manuscript_nonVP_growth_unit_coefficient {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧
      ∀ {G : Type u} [Group G],
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      (¬ IsVirtuallyPolycyclic G) → ∀ R : ℝ, R₀ ≤ R →
        Real.exp ((Real.log R) ^ (2 - η)) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  obtain ⟨δ, hδ, hδmax, hδη⟩ := exists_inner_growth_parameter hη
  obtain ⟨b, hb, hgrowth⟩ := manuscript_nonVP_growth_two_sub.{u} hδ hδmax
  obtain ⟨L₀, hL₀, habsorb⟩ := exists_uniform_lower_power_threshold hb
    (by linarith : 0 < η - δ)
  refine ⟨Real.exp L₀, Real.exp_le_exp.mpr hL₀, ?_⟩
  intro G _ S hgen hG R hR
  have hlog : L₀ ≤ Real.log R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hR
  have hRone : 1 ≤ R := (Real.one_lt_exp_iff.mpr
    (by linarith : 0 < L₀)).le.trans hR
  have hpower := habsorb (Real.log R) hlog (2 - η)
  have heq : (2 - η) + (η - δ) = 2 - δ := by ring
  rw [heq] at hpower
  exact (Real.exp_le_exp.mpr hpower).trans (hgrowth S hgen hG R hRone)

/-- The same coefficient-one threshold is uniform over all finite nonabelian
simple groups and finite generating sets, at radii through the actual diameter. -/
theorem manuscript_finite_simple_growth_unit_coefficient {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧
      ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
      ∀ (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤),
      (¬ ∀ x y : G, x * y = y * x) → ∀ R : ℝ,
      R₀ ≤ R → R ≤ manuscriptWordDiameter S hgen →
        Real.exp ((Real.log R) ^ (2 - η)) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  obtain ⟨δ, hδ, hδmax, hδη⟩ := exists_inner_growth_parameter hη
  obtain ⟨b, hb, hgrowth⟩ := manuscript_finite_simple_log_growth_two_sub.{u} hδ hδmax
  obtain ⟨L₀, hL₀, habsorb⟩ := exists_uniform_lower_power_threshold hb
    (by linarith : 0 < η - δ)
  refine ⟨Real.exp L₀, Real.exp_le_exp.mpr hL₀, ?_⟩
  intro G _ _ _ S hgen hnonab R hR hdiam
  have hlog : L₀ ≤ Real.log R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hR
  have hRone : 1 ≤ R := (Real.one_lt_exp_iff.mpr
    (by linarith : 0 < L₀)).le.trans hR
  have hpower := habsorb (Real.log R) hlog (2 - η)
  have heq : (2 - η) + (η - δ) = 2 - δ := by ring
  rw [heq] at hpower
  have hbound := hpower.trans (hgrowth S hgen hnonab R hRone hdiam)
  have hcard : (0 : ℝ) < (manuscriptWordBall S R).card := by
    rw [manuscriptWordBall_eq_wordBall]
    exact_mod_cast Finset.card_pos.mpr ⟨1, wordBall_one_mem (S ∪ S⁻¹) _⟩
  simpa only [Real.exp_log hcard] using Real.exp_le_exp.mpr hbound

/-- Precise uniform meaning of diameter `exp((log |G|)^(1/2+o(1)))`:
the leading coefficient is one beyond a common natural group-size threshold. -/
theorem manuscript_finite_simple_diameter_unit_coefficient {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
      N ≤ Nat.card G →
      ∀ (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤),
      (¬ ∀ x y : G, x * y = y * x) →
      (manuscriptWordDiameter S hgen : ℝ) ≤
        Real.exp ((Real.log (Nat.card G : ℝ)) ^ (0.5 + ε)) := by
  classical
  obtain ⟨C, hC, hdiam⟩ := manuscript_finite_simple_diameter_half_add.{u}
    (by linarith : 0 < ε / 2)
  obtain ⟨L₀, _, habsorb⟩ := exists_uniform_upper_power_threshold
    (by linarith : 0 < C) (by linarith : 0 < ε / 2)
  let N := max 2 ⌈Real.exp L₀⌉₊
  refine ⟨N, le_max_left _ _, ?_⟩
  intro G _ _ _ hsize S hgen hnonab
  have hsizeReal : Real.exp L₀ ≤ (Nat.card G : ℝ) := by
    calc
      _ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := by exact_mod_cast le_max_right 2 ⌈Real.exp L₀⌉₊
      _ ≤ (Nat.card G : ℝ) := by exact_mod_cast hsize
  have hlog : L₀ ≤ Real.log (Nat.card G : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hsizeReal
  have hpower := habsorb (Real.log (Nat.card G : ℝ)) hlog (0.5 + ε / 2)
  have heq : (0.5 + ε / 2) + ε / 2 = 0.5 + ε := by ring
  rw [heq] at hpower
  exact (hdiam S hgen hnonab).trans (Real.exp_le_exp.mpr hpower)

/-- The main criterion also covers every positive upper degree. Below degree
one, actual infinite-group linear growth gives the contradiction immediately. -/
theorem manuscript_single_scale_VP_positive_degree {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G : Type u} [Group G],
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      ∀ R d : ℝ, 0 < d → Real.exp (C * d ^ (1 + ε)) ≤ R →
        ((manuscriptWordBall S R).card : ℝ) ≤ R ^ d → IsVirtuallyPolycyclic G := by
  classical
  obtain ⟨C, hC, hVP⟩ := manuscript_single_scale_virtuallyPolycyclic.{u} hε
  refine ⟨C, hC, ?_⟩
  intro G _ S hgen R d hd hscale hvol
  by_cases hlarge : 1 ≤ d
  · exact hVP S hgen R d hlarge hscale hvol
  · have hR : 1 < R := (Real.one_lt_exp_iff.mpr
      (mul_pos (by linarith : 0 < C) (Real.rpow_pos_of_pos hd _))).trans_le hscale
    by_contra hnonVP
    let := infinite_of_nonVirtuallyPolycyclic hnonVP
    obtain ⟨hsym, hgen'⟩ := symmetrized_generators S hgen
    rw [manuscriptWordBall_eq_wordBall] at hvol
    have hdegree := one_lt_degree_of_nonexhaustion (S ∪ S⁻¹) hsym hgen' hR.le hvol
      (wordBall (S ∪ S⁻¹) ⌊R⌋₊).exists_notMem
    linarith

/-- Degree zero is also covered: its polynomial upper bound forces the
radius-one ball to be a singleton, so the actual generated group is trivial. -/
theorem manuscript_single_scale_VP_nonnegative_degree {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G : Type u} [Group G],
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      ∀ R d : ℝ, 0 ≤ d → Real.exp (C * d ^ (1 + ε)) ≤ R →
        ((manuscriptWordBall S R).card : ℝ) ≤ R ^ d → IsVirtuallyPolycyclic G := by
  classical
  obtain ⟨C, hC, hVP⟩ := manuscript_single_scale_VP_positive_degree.{u} hε
  refine ⟨C, hC, ?_⟩
  intro G _ S hgen R d hd hscale hvol
  by_cases hpos : 0 < d
  · exact hVP S hgen R d hpos hscale hvol
  · have hd0 : d = 0 := by linarith
    subst d
    have hRone : 1 ≤ R := by
      simpa only [Real.zero_rpow (by linarith : 1 + ε ≠ 0), mul_zero, Real.exp_zero] using hscale
    have hcard : ((wordBall (S ∪ S⁻¹) ⌊R⌋₊).card : ℝ) ≤ 1 := by
      simpa only [manuscriptWordBall_eq_wordBall, Real.rpow_zero] using hvol
    have hcardNat : (wordBall (S ∪ S⁻¹) ⌊R⌋₊).card ≤ 1 := by exact_mod_cast hcard
    have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hRone)
    obtain ⟨hsym, hgen'⟩ := symmetrized_generators S hgen
    have hstable : wordBall (S ∪ S⁻¹) (0 + 1) ⊆ wordBall (S ∪ S⁻¹) 0 := by
      intro g hg
      have heq := (Finset.card_le_one.mp hcardNat) g (wordBall_mono _ hn hg)
        1 (wordBall_one_mem _ _)
      simpa only [wordBall_zero, Finset.mem_singleton] using heq
    have hall := wordBall_exhausted_of_stabilization (S ∪ S⁻¹) hsym hgen' hstable
    let : Finite G := Finite.of_injective (fun _ : G => ()) (by
      intro a b _
      have ha : a = 1 := by simpa only [wordBall_zero, Finset.mem_singleton] using hall a
      have hb : b = 1 := by simpa only [wordBall_zero, Finset.mem_singleton] using hall b
      exact ha.trans hb.symm)
    exact isVirtuallyPolycyclic_of_finite

end Vtlean.Finitary
