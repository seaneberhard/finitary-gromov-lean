import Vtlean.Finitary.BinaryWordPingPong
import Vtlean.Finitary.ManuscriptGrowthEndpoints

/-! # Exponential binary-word growth at literal real word-ball radii -/

namespace Vtlean.Finitary

open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- Rounding a real radius loses at most half the binary-word count once
the radius is at least twice the common letter budget. -/
theorem exp_le_wordBall_card_of_binaryWords (S : Finset G) {a b : G} {L : ℕ}
    (hL : 0 < L) (ha : a ∈ wordBall S L) (hb : b ∈ wordBall S L)
    (hfree : BinaryWordsInjective a b) {R : ℝ} (hR : 2 * (L : ℝ) ≤ R) :
    Real.exp (Real.log 2 / (2 * (L : ℝ)) * R) ≤ ((wordBall S ⌊R⌋₊).card : ℝ) := by
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  let n := ⌊R / (L : ℝ)⌋₊
  have hupper : (n : ℝ) * L ≤ R :=
    (le_div_iff₀ hLreal).mp (Nat.floor_le (div_nonneg hRpos.le hLreal.le))
  have hlower : R < ((n : ℝ) + 1) * L :=
    (div_lt_iff₀ hLreal).mp (Nat.lt_floor_add_one (R / (L : ℝ)))
  have hhalf : R ≤ 2 * (L : ℝ) * n := by nlinarith
  have hbudget : L * n ≤ ⌊R⌋₊ := Nat.le_floor (by
    push_cast
    nlinarith)
  have hcount : (2 : ℝ) ^ n ≤ ((wordBall S ⌊R⌋₊).card : ℝ) := by
    exact_mod_cast two_pow_le_wordBall_card_of_binaryWords_radius S ha hb hfree hbudget
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexponent : Real.log 2 / (2 * (L : ℝ)) * R ≤ (n : ℝ) * Real.log 2 := by
    calc
      _ = Real.log 2 * (R / (2 * (L : ℝ))) := by ring
      _ ≤ Real.log 2 * n := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ))).mpr
          (by nlinarith : R ≤ (n : ℝ) * (2 * (L : ℝ)))) hlog
      _ = _ := mul_comm _ _
  calc
    _ ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexponent
    _ = (2 : ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := hcount

/-- Arbitrary symmetric generators supply the budgets of a proved binary pair.
The positive exponential coefficient and threshold are constructed internally. -/
theorem exists_exponential_wordBall_growth_of_binaryWords (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {a b : G} (hfree : BinaryWordsInjective a b) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((wordBall S ⌊R⌋₊).card : ℝ) := by
  obtain ⟨La, ha⟩ := exists_mem_wordBall S hsym hgen a
  obtain ⟨Lb, hb⟩ := exists_mem_wordBall S hsym hgen b
  let L := max 1 (max La Lb)
  have hL : 0 < L := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have ha' : a ∈ wordBall S L := wordBall_mono S
    ((le_max_left La Lb).trans (le_max_right 1 (max La Lb))) ha
  have hb' : b ∈ wordBall S L := wordBall_mono S
    ((le_max_right La Lb).trans (le_max_right 1 (max La Lb))) hb
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨Real.log 2 / (2 * (L : ℝ)), 2 * (L : ℝ),
    div_pos (Real.log_pos (by norm_num)) (by positivity), ?_, ?_⟩
  · have : (1 : ℝ) ≤ L := by exact_mod_cast le_max_left 1 (max La Lb)
    linarith
  · intro R hR
    exact exp_le_wordBall_card_of_binaryWords S hL ha' hb' hfree hR

/-- The same proved witness gives exponential growth for the manuscript's
literal inverse-adjoined metric and any finite whole-group generating set. -/
theorem exists_exponential_manuscript_growth_of_binaryWords (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {a b : G}
    (hfree : BinaryWordsInjective a b) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  simpa only [manuscriptWordBall_eq_wordBall] using
    exists_exponential_wordBall_growth_of_binaryWords (S ∪ S⁻¹)
      (symmetrized_generators S hgen).1 (symmetrized_generators S hgen).2 hfree

/-- The explicit real affine ping-pong criterion supplies actual exponential
growth, rather than accepting exponential growth or word freeness as an input. -/
theorem exists_exponential_manuscript_growth_of_real_affine_contractions
    [MulAction G ℝ] (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {a b : G} {q : ℝ} (hq : 2 < q)
    (ha : ∀ x : ℝ, a • x = x / q)
    (hb : ∀ x : ℝ, b • x = (x + q - 1) / q) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) :=
  exists_exponential_manuscript_growth_of_binaryWords S hgen
    (binaryWordsInjective_of_real_affine_contractions hq ha hb)

end Vtlean.Finitary
