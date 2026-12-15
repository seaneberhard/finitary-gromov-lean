import Vtlean.Finitary.SimpleMultiscaleRecursion
import Vtlean.Finitary.MultiscaleGrowthInversion

/-! # Uniform finite-simple growth at every exponent below two -/

namespace Vtlean.Finitary

universe u

/-- Uniform growth for every finite nonabelian simple group and its symmetric
finite generating sets, including radius one and the diameter endpoint. -/
def FiniteSimpleUniformLogGrowth (α b : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G] [Finite G] [IsSimpleGroup G],
    ∀ (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
      (hgen : Subgroup.closure (S : Set G) = ⊤),
    (¬ ∀ x y : G, x * y = y * x) →
    ∀ R : ℝ, 1 ≤ R → R ≤ wordDiameter S hsym hgen →
      b * (Real.log R) ^ α ≤ Real.log ((wordBall S ⌊R⌋₊).card : ℝ)

/-- Linear growth supplies the uniform initial exponent. -/
theorem finite_simple_uniform_log_growth_one : FiniteSimpleUniformLogGrowth.{u} 1 1 := by
  intro G _ _ _ _ S hsym hgen _ R hR hdiam
  have hlinear := radius_lt_card_wordBall_of_le_diameter S hsym hgen (by linarith) hdiam
  simpa only [Real.rpow_one, one_mul] using
    Real.log_le_log (by linarith : 0 < R) hlinear.le

/-- The actual recursive degree bound supplies the uniform group-theoretic
bootstrap implication. The new positive coefficient is chosen before the group. -/
theorem finite_simple_uniform_log_growth_improvement {α b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hb : 0 < b)
    (hgrowth : FiniteSimpleUniformLogGrowth.{u} α b) (n : ℕ) (hn : 0 < n) :
    ∃ b' : ℝ, 0 < b' ∧ b' ≤ 1 ∧
      FiniteSimpleUniformLogGrowth.{u} (multiscaleExponentStep n α) b' := by
  obtain ⟨C, hC, hdegree⟩ := exists_uniform_finite_simple_multiscale_degree_bound hα hαmax hb n hn
  let p := 2 / α + 1 / (n : ℝ)
  have hαp : 0 < α := by linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p := by dsimp only [p]; positivity
  have hCp : 0 < C := by linarith
  obtain ⟨hcoeff, hcoeffmax⟩ := multiscaleGrowthCoefficient_bounds (p := p) hCp
  refine ⟨multiscaleGrowthCoefficient C p, hcoeff, hcoeffmax, ?_⟩
  intro G _ _ _ _ S hsym hgen hnonab R hR hdiam
  have hlinear := radius_lt_card_wordBall_of_le_diameter S hsym hgen (by linarith) hdiam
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
  exact hdegree S hsym hgen R (ballGrowthDegree S R) hnonab hd hRp hdiam
    (wordBall_card_eq_rpow_degree S hRp).le
    (fun U hs hg r hr hdiamU => hgrowth U hs hg hnonab r hr.le hdiamU)

/-- Every finite numerical bootstrap stage gives uniform growth for finite
nonabelian simple groups. -/
theorem exists_finite_simple_multiscale_log_growth (n : ℕ) (hn : 0 < n) (t : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      FiniteSimpleUniformLogGrowth.{u} (multiscaleExponent n t) b := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  induction t with
  | zero => exact ⟨1, zero_lt_one, le_rfl, finite_simple_uniform_log_growth_one⟩
  | succ t ih =>
    obtain ⟨b, hb, _, hgrowth⟩ := ih
    obtain ⟨hα, hαmax⟩ := multiscaleExponent_bounds hnp t
    exact finite_simple_uniform_log_growth_improvement hα hαmax hb hgrowth n hn

/-- The manuscript's uniform `2-η` finite-simple logarithmic growth theorem,
including all real radii from one through the actual diameter. -/
theorem finite_simple_log_growth_two_sub {η : ℝ} (hη : 0 < η) (hηmax : η < 1) :
    ∃ b : ℝ, 0 < b ∧ FiniteSimpleUniformLogGrowth.{u} (2 - η) b := by
  obtain ⟨n, t, hn, hexp⟩ := exists_multiscaleExponent_ge_two_sub hη
  obtain ⟨b, hb, hbmax, hgrowth⟩ :=
    exists_finite_simple_multiscale_log_growth n (by omega : 0 < n) t
  refine ⟨b, hb, ?_⟩
  intro G _ _ _ _ S hsym hgen hnonab R hR hdiam
  by_cases hlarge : 1 ≤ Real.log R
  · exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlarge hexp) hb.le).trans
        (hgrowth S hsym hgen hnonab R hR hdiam)
  · have hpow : (Real.log R) ^ (2 - η) ≤ Real.log R := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (Real.log_nonneg hR) (le_of_lt (lt_of_not_ge hlarge))
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 ≤ 2 - η)
    have hlinear := finite_simple_uniform_log_growth_one S hsym hgen hnonab R hR hdiam
    calc
      _ ≤ 1 * (Real.log R) ^ (2 - η) := mul_le_mul_of_nonneg_right hbmax
        (Real.rpow_nonneg (Real.log_nonneg hR) _)
      _ ≤ Real.log R := by simpa only [one_mul] using hpow
      _ ≤ Real.log ((wordBall S ⌊R⌋₊).card : ℝ) := by
        simpa only [one_mul, Real.rpow_one] using hlinear

/-- Exponential form for the same coefficient, chosen uniformly over groups. -/
theorem finite_simple_growth_two_sub {η : ℝ} (hη : 0 < η) (hηmax : η < 1) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] [DecidableEq G] [Finite G] [IsSimpleGroup G],
      ∀ (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
        (hgen : Subgroup.closure (S : Set G) = ⊤),
      (¬ ∀ x y : G, x * y = y * x) →
      ∀ R : ℝ, 1 ≤ R → R ≤ wordDiameter S hsym hgen →
        Real.exp (b * (Real.log R) ^ (2 - η)) ≤ ((wordBall S ⌊R⌋₊).card : ℝ) := by
  obtain ⟨b, hb, hgrowth⟩ := finite_simple_log_growth_two_sub.{u} hη hηmax
  refine ⟨b, hb, ?_⟩
  intro G _ _ _ _ S hsym hgen hnonab R hR hdiam
  have hcard : (0 : ℝ) < (wordBall S ⌊R⌋₊).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, wordBall_one_mem S _⟩
  simpa only [Real.exp_log hcard] using
    Real.exp_le_exp.mpr (hgrowth S hsym hgen hnonab R hR hdiam)

end Vtlean.Finitary
