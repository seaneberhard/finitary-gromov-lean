import Vtlean.Finitary.JNVPMultiscaleRecursion
import Vtlean.Finitary.MultiscaleGrowthInversion

/-! # Uniform growth below exponent two in non-VP groups -/

namespace Vtlean.Finitary

universe u

/-- Uniform logarithmic growth for every actual finite symmetric generating set.
Finite generation is supplied by the set's whole-group closure. -/
def NonVPUniformLogGrowth (α b : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G],
    ∀ (S : Finset G) (_hsym : ∀ s ∈ S, s⁻¹ ∈ S)
      (_hgen : Subgroup.closure (S : Set G) = ⊤),
    (¬ IsVirtuallyPolycyclic G) →
    ∀ R : ℝ, 1 ≤ R →
      b * (Real.log R) ^ α ≤ Real.log ((wordBall S ⌊R⌋₊).card : ℝ)

/-- Every finite group is VP, so a non-VP group is infinite. -/
theorem infinite_of_nonVirtuallyPolycyclic {G : Type*} [Group G]
    (hG : ¬ IsVirtuallyPolycyclic G) : Infinite G := by
  cases finite_or_infinite G with
  | inl h => exact False.elim (hG isVirtuallyPolycyclic_of_finite)
  | inr h => exact h

/-- Infinitude supplies actual nonexhaustion and hence uniform linear growth. -/
theorem nonVP_uniform_log_growth_one : NonVPUniformLogGrowth.{u} 1 1 := by
  intro G _ _ S hsym hgen hG R hR
  let := infinite_of_nonVirtuallyPolycyclic hG
  have hlinear := radius_lt_card_wordBall_of_nonexhaustion S hsym hgen
    (wordBall S ⌊R⌋₊).exists_notMem
  simpa only [Real.rpow_one, one_mul] using
    Real.log_le_log (by linarith : 0 < R) hlinear.le

/-- Actual changing-group degree induction gives the genuine uniform bootstrap
implication, with its new coefficient chosen before every group and metric. -/
theorem nonVP_uniform_log_growth_improvement {α b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hb : 0 < b)
    (hgrowth : NonVPUniformLogGrowth.{u} α b) (n : ℕ) (hn : 0 < n) :
    ∃ b' : ℝ, 0 < b' ∧ b' ≤ 1 ∧
      NonVPUniformLogGrowth.{u} (multiscaleExponentStep n α) b' := by
  obtain ⟨C, hC, hdegree⟩ := exists_uniform_nonVP_multiscale_degree_bound.{u}
    hα hαmax hb n hn
  let p := 2 / α + 1 / (n : ℝ)
  have hαp : 0 < α := by linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p := by dsimp only [p]; positivity
  have hCp : 0 < C := by linarith
  obtain ⟨hcoeff, hcoeffmax⟩ := multiscaleGrowthCoefficient_bounds (p := p) hCp
  refine ⟨multiscaleGrowthCoefficient C p, hcoeff, hcoeffmax, ?_⟩
  intro G _ _ S hsym hgen hG R hR
  let := infinite_of_nonVirtuallyPolycyclic hG
  have hlinear := radius_lt_card_wordBall_of_nonexhaustion S hsym hgen
    (wordBall S ⌊R⌋₊).exists_notMem
  have hloglinear : Real.log R ≤ Real.log ((wordBall S ⌊R⌋₊).card : ℝ) :=
    Real.log_le_log (by linarith : 0 < R) hlinear.le
  rw [multiscaleExponentStep_eq_scale hnp hαp]
  apply log_growth_of_multiscale_degree_bound hCp hp (Real.log_nonneg hR) hloglinear
  intro hlarge
  have hRp : 1 < R := by
    by_contra h
    have heq : R = 1 := by linarith
    simp only [heq, Real.log_one] at hlarge
    linarith
  have hL : 0 < Real.log R := Real.log_pos hRp
  have hd : 1 ≤ ballGrowthDegree S R := by
    rw [ballGrowthDegree, le_div_iff₀ hL, one_mul]
    exact hloglinear
  exact hdegree S hsym hgen R (ballGrowthDegree S R) hG hd hRp
    (wordBall_card_eq_rpow_degree S hRp).le
    (fun U hs hg hnonVP r hr => hgrowth U hs hg hnonVP r hr.le)

/-- Each finite numerical stage is realized by actual uniform non-VP growth. -/
theorem exists_nonVP_multiscale_log_growth (n : ℕ) (hn : 0 < n) (t : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      NonVPUniformLogGrowth.{u} (multiscaleExponent n t) b := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  induction t with
  | zero => exact ⟨1, zero_lt_one, le_rfl, nonVP_uniform_log_growth_one⟩
  | succ t ih =>
    obtain ⟨b, hb, _, hgrowth⟩ := ih
    obtain ⟨hα, hαmax⟩ := multiscaleExponent_bounds hnp t
    exact nonVP_uniform_log_growth_improvement hα hαmax hb hgrowth n hn

/-- Uniform non-VP logarithmic growth at every exponent strictly between one
and two, for all real radii at least one. No improvement input remains. -/
theorem nonVP_log_growth_two_sub {η : ℝ} (hη : 0 < η) (hηmax : η < 1) :
    ∃ b : ℝ, 0 < b ∧ NonVPUniformLogGrowth.{u} (2 - η) b := by
  obtain ⟨n, t, hn, hexp⟩ := exists_multiscaleExponent_ge_two_sub hη
  obtain ⟨b, hb, hbmax, hgrowth⟩ :=
    exists_nonVP_multiscale_log_growth n (by omega : 0 < n) t
  refine ⟨b, hb, ?_⟩
  intro G _ _ S hsym hgen hG R hR
  by_cases hlarge : 1 ≤ Real.log R
  · exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlarge hexp) hb.le).trans
        (hgrowth S hsym hgen hG R hR)
  · have hpow : (Real.log R) ^ (2 - η) ≤ Real.log R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (Real.log_nonneg hR) (le_of_lt (lt_of_not_ge hlarge))
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 ≤ 2 - η)
    have hlinear := nonVP_uniform_log_growth_one S hsym hgen hG R hR
    calc
      _ ≤ 1 * (Real.log R) ^ (2 - η) := mul_le_mul_of_nonneg_right hbmax
        (Real.rpow_nonneg (Real.log_nonneg hR) _)
      _ ≤ Real.log R := by simpa only [one_mul] using hpow
      _ ≤ Real.log ((wordBall S ⌊R⌋₊).card : ℝ) := by
        simpa only [one_mul, Real.rpow_one] using hlinear

/-- Exponential form with the same positive coefficient, uniform over groups. -/
theorem nonVP_growth_two_sub {η : ℝ} (hη : 0 < η) (hηmax : η < 1) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] [DecidableEq G],
      ∀ (S : Finset G) (_hsym : ∀ s ∈ S, s⁻¹ ∈ S)
        (_hgen : Subgroup.closure (S : Set G) = ⊤),
      (¬ IsVirtuallyPolycyclic G) →
      ∀ R : ℝ, 1 ≤ R →
        Real.exp (b * (Real.log R) ^ (2 - η)) ≤ ((wordBall S ⌊R⌋₊).card : ℝ) := by
  obtain ⟨b, hb, hgrowth⟩ := nonVP_log_growth_two_sub.{u} hη hηmax
  refine ⟨b, hb, ?_⟩
  intro G _ _ S hsym hgen hG R hR
  have hcard : (0 : ℝ) < (wordBall S ⌊R⌋₊).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, wordBall_one_mem S _⟩
  simpa only [Real.exp_log hcard] using
    Real.exp_le_exp.mpr (hgrowth S hsym hgen hG R hR)

end Vtlean.Finitary
