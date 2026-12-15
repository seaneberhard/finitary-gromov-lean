import Vtlean.Finitary.AffineContractionPingPong
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Converting proved exponential growth into all-positive-error log growth -/

namespace Vtlean.Finitary

open Filter
open scoped Pointwise

/-- Exponential radius growth eventually dominates every fixed logarithmic power,
including negative exponents. The coefficient is absorbed into the threshold. -/
theorem exists_logPower_exponential_threshold {c : ℝ} (hc : 0 < c) (p : ℝ) :
    ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (Real.log R) ^ p ≤ c * R := by
  obtain ⟨L₀, hbound⟩ := eventually_atTop.mp
    ((isLittleO_rpow_exp_atTop p).bound hc)
  let L := max 1 L₀
  refine ⟨Real.exp L, Real.exp_le_exp.mpr (le_max_left _ _), ?_⟩
  intro R hR
  have hL : L ≤ Real.log R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L) hR
  have hlog : 0 ≤ Real.log R := by
    linarith [le_max_left 1 L₀]
  have hp := hbound (Real.log R) ((le_max_right 1 L₀).trans hL)
  have hRpos : 0 < R := lt_of_lt_of_le (Real.exp_pos L) hR
  simpa only [Real.norm_eq_abs, Real.exp_log hRpos,
    abs_of_nonneg (Real.rpow_nonneg hlog p),
    abs_of_pos hRpos] using hp

/-- A genuine eventual exponential lower bound, together with a two-point bound
at small radii, gives the logarithmic growth estimate at every `R≥e`.
The interval below the exponential threshold is controlled explicitly. -/
theorem exists_logPower_growth_of_eventual_exponential (F : ℝ → ℝ)
    (htwo : ∀ R : ℝ, Real.exp 1 ≤ R → 2 ≤ F R)
    {c R₁ : ℝ} (hc : 0 < c)
    (hexp : ∀ R : ℝ, R₁ ≤ R → Real.exp (c * R) ≤ F R) (p : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ R : ℝ, Real.exp 1 ≤ R →
      Real.exp (b * (Real.log R) ^ p) ≤ F R := by
  let q := max p 1
  have hq : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  obtain ⟨R₂, hR₂, hpower⟩ := exists_logPower_exponential_threshold hc q
  let R₀ := max R₁ R₂
  have hR₀ : Real.exp 1 ≤ R₀ := hR₂.trans (le_max_right _ _)
  have hlog₀ : 1 ≤ Real.log R₀ := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR₀
  let A := (Real.log R₀) ^ q
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  let b := min 1 (Real.log 2 / A)
  have hb : 0 < b := lt_min (by norm_num) (div_pos (Real.log_pos (by norm_num)) hA)
  refine ⟨b, hb, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le (Real.exp_pos 1) hR
  have hlog : 1 ≤ Real.log R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR
  have hpq : (Real.log R) ^ p ≤ (Real.log R) ^ q :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  by_cases hlarge : R₀ ≤ R
  · have hcoef : b * (Real.log R) ^ p ≤ (Real.log R) ^ q :=
      (mul_le_mul_of_nonneg_left hpq hb.le).trans (by
        simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (Real.log 2 / A))
          (Real.rpow_nonneg (by linarith : 0 ≤ Real.log R) q))
    exact (Real.exp_le_exp.mpr (hcoef.trans
      (hpower R ((le_max_right R₁ R₂).trans hlarge)))).trans
        (hexp R ((le_max_left R₁ R₂).trans hlarge))
  · have hlogupper : Real.log R ≤ Real.log R₀ :=
      Real.log_le_log hRpos (le_of_not_ge hlarge)
    have hpowupper : (Real.log R) ^ p ≤ A := hpq.trans
      (Real.rpow_le_rpow (by linarith : 0 ≤ Real.log R) hlogupper hq)
    have hcoef : b * A ≤ Real.log 2 :=
      (le_div_iff₀ hA).mp (min_le_right 1 (Real.log 2 / A))
    calc
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left hpowupper hb.le).trans hcoef)
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ F R := htwo R hR

variable {G : Type*} [Group G] [DecidableEq G]

/-- A proved binary pair gives every fixed log-power bound at every `R≥e`,
with the group's infinitude and small-radius bound derived internally. -/
theorem exists_manuscript_logPower_growth_of_binaryWords (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {a b : G}
    (hfree : BinaryWordsInjective a b) (p : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ R : ℝ, Real.exp 1 ≤ R →
      Real.exp (b * (Real.log R) ^ p) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  have : Infinite G := infinite_of_binaryWords hfree
  obtain ⟨c, R₁, hc, _, hexp⟩ :=
    exists_exponential_manuscript_growth_of_binaryWords S hgen hfree
  apply exists_logPower_growth_of_eventual_exponential
    (fun R => ((manuscriptWordBall S R).card : ℝ)) ?_ hc hexp p
  intro R hR
  obtain ⟨hsym, hgen'⟩ := symmetrized_generators S hgen
  have hlinear := radius_lt_card_wordBall_of_nonexhaustion (S ∪ S⁻¹) hsym hgen'
    (wordBall (S ∪ S⁻¹) ⌊R⌋₊).exists_notMem
  have htwo : (2 : ℝ) < Real.exp 1 := by
    convert Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0) using 1
    norm_num
  simpa only [manuscriptWordBall_eq_wordBall] using ((htwo.le.trans hR).trans hlinear.le)

/-- For nonnegative logarithmic powers, the same bound extends to every
`R≥1`. The actual radius-one ball controls the interval from one to `e`. -/
theorem exists_manuscript_nonnegative_logPower_growth_of_binaryWords (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {a b : G}
    (hfree : BinaryWordsInjective a b) {p : ℝ} (hp : 0 ≤ p) :
    ∃ b : ℝ, 0 < b ∧ ∀ R : ℝ, 1 ≤ R →
      Real.exp (b * (Real.log R) ^ p) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  have : Infinite G := infinite_of_binaryWords hfree
  obtain ⟨b, hb, hgrowth⟩ := exists_manuscript_logPower_growth_of_binaryWords S hgen hfree p
  let b' := min b (Real.log 2)
  have hb' : 0 < b' := lt_min hb (Real.log_pos (by norm_num))
  refine ⟨b', hb', ?_⟩
  intro R hR
  have hRpos : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  by_cases hlarge : Real.exp 1 ≤ R
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (min_le_left b (Real.log 2)) (Real.rpow_nonneg hlog p))).trans (hgrowth R hlarge)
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
        ((mul_le_mul_of_nonneg_left hpower hb'.le).trans (by
          simpa only [mul_one] using min_le_right b (Real.log 2)))
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ _ := htwo

/-- A strict contraction and nonzero translation give the manuscript's
`2-η` lower bound at every `R≥e`, for every positive error parameter. -/
theorem exists_manuscript_two_sub_growth_of_contraction_translation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
    (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {a t : G} (T : E →L[ℝ] E) {v : E} (hT : ‖T‖ < 1) (hv : v ≠ 0)
    (ha : ∀ x : E, a • x = T x) (ht : ∀ x : E, t • x = x + v)
    (η : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ R : ℝ, Real.exp 1 ≤ R →
      Real.exp (b * (Real.log R) ^ (2 - η)) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  obtain ⟨n, hn⟩ := exists_binaryWordsInjective_of_contraction_translation T hT hv ha ht
  exact exists_manuscript_logPower_growth_of_binaryWords S hgen hn (2 - η)

end Vtlean.Finitary
