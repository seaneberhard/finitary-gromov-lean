import Vtlean.Finitary.GeneratorReduction
import Vtlean.Finitary.SeedScale
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Symmetric generator reduction under polynomial growth -/

open scoped Pointwise

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- Passing to a smaller generating set decreases every actual word ball. -/
theorem wordBall_subset_of_generators_subset {A S : Finset G} (hAS : A ⊆ S) (n : ℕ) :
    wordBall A n ⊆ wordBall S n :=
  Finset.pow_subset_pow_left (Finset.insert_subset_insert 1 hAS)

/-- Every word-length bound for the smaller generating set holds for the original one. -/
theorem wordLength_le_of_generators_subset (A S : Finset G) (hAS : A ⊆ S)
    (hsymA : ∀ a ∈ A, a⁻¹ ∈ A) (hgenA : Subgroup.closure (A : Set G) = ⊤)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hgenS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    wordLength S hsymS hgenS g ≤ wordLength A hsymA hgenA g :=
  (wordLength_le_iff S hsymS hgenS _ _).mpr
    (wordBall_subset_of_generators_subset hAS _ (mem_wordBall_length A hsymA hgenA g))

/-- Symmetrization keeps the set inside the original symmetric generators and
costs at most a factor of two in cardinality. -/
theorem symmetric_generating_subset (S A : Finset G) (hAS : A ⊆ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgenA : Subgroup.closure (A : Set G) = ⊤) :
    A ∪ A⁻¹ ⊆ S ∧ (∀ x ∈ A ∪ A⁻¹, x⁻¹ ∈ A ∪ A⁻¹) ∧
      Subgroup.closure ((A ∪ A⁻¹ : Finset G) : Set G) = ⊤ ∧ (A ∪ A⁻¹).card ≤ 2 * A.card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hAS hx
    · have hi : x⁻¹ ∈ A := by simpa using Finset.inv_mem_inv hx
      simpa only [inv_inv] using hsym x⁻¹ (hAS hi)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.inv_mem_inv hx)
    · exact Finset.mem_union_left _ (by simpa using Finset.inv_mem_inv hx)
  · apply top_unique
    rw [← hgenA]
    exact Subgroup.closure_mono (fun x hx => Finset.mem_union_left _ hx)
  · have h := Finset.card_union_le A A⁻¹
    rw [Finset.card_inv] at h
    omega

/-- The actual dyadic logarithm of the volume is bounded by the growth exponent. -/
theorem natLog_wordBall_le_polynomial (S : Finset G) {R d : ℝ} (hR : 0 < R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d) :
    (Nat.log 2 (wordBall S ⌊R⌋₊).card : ℝ) ≤ d * Real.log R / Real.log 2 := by
  have hcard : (0 : ℝ) < (wordBall S ⌊R⌋₊).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, wordBall_one_mem S ⌊R⌋₊⟩
  have hlog := Real.log_le_log hcard hvol
  rw [Real.log_rpow hR] at hlog
  calc _ ≤ Real.log ((wordBall S ⌊R⌋₊).card : ℝ) / Real.log 2 := Real.natLog_le_logb _ _
    _ ≤ _ := div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Polynomial growth supplies a generating subset with the sharp dyadic cardinal bound. -/
theorem exists_generating_subset_of_polynomial_growth (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 0 < R) (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hscale : d * Real.log R / Real.log 2 + 1 ≤ R) :
    ∃ A : Finset G, A ⊆ S ∧ Subgroup.closure (A : Set G) = ⊤ ∧
      IrredundantGenerators A ∧ (A.card : ℝ) ≤ d * Real.log R / Real.log 2 := by
  have hlog := natLog_wordBall_le_polynomial S hR hvol
  have hscale' : Nat.log 2 (wordBall S ⌊R⌋₊).card + 1 ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  obtain ⟨A, hAS, hgenA, hA, hcard⟩ := exists_generating_subset_card_le_log S hsym hgen hscale'
  refine ⟨A, hAS, hgenA, hA, ?_⟩
  exact (by exact_mod_cast hcard : (A.card : ℝ) ≤ Nat.log 2 (wordBall S ⌊R⌋₊).card).trans hlog

/-- The symmetric set needed by the growth reduction has at most `2d log₂ R` generators. -/
theorem exists_symmetric_generators_of_polynomial_growth (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 0 < R) (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hscale : d * Real.log R / Real.log 2 + 1 ≤ R) :
    ∃ B : Finset G, B ⊆ S ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧ Subgroup.closure (B : Set G) = ⊤ ∧
      (B.card : ℝ) ≤ 2 * d * Real.log R / Real.log 2 ∧
      ∀ n : ℕ, wordBall B n ⊆ wordBall S n := by
  obtain ⟨A, hAS, hgenA, _, hcard⟩ := exists_generating_subset_of_polynomial_growth S hsym hgen hR hvol hscale
  obtain ⟨hBS, hsymB, hgenB, hcardB⟩ := symmetric_generating_subset S A hAS hsym hgenA
  refine ⟨A ∪ A⁻¹, hBS, hsymB, hgenB, ?_, wordBall_subset_of_generators_subset hBS⟩
  have hc : ((A ∪ A⁻¹).card : ℝ) ≤ 2 * A.card := by exact_mod_cast hcardB
  apply hc.trans
  convert mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2) using 1; ring

/-- The generator-reduction radius condition follows from the existing absolute
logarithmic scale, independently of the original generator count. -/
theorem generator_reduction_scale_of_log {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hscale : 100000000 * (Real.log d + 1) ≤ Real.log R) :
    d * Real.log R / Real.log 2 + 1 ≤ R := by
  have hnum := seed_numerator_le_rpow hR hd hscale
  have hp : R ^ (0.01 : ℝ) ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (0.01 : ℝ) ≤ 1)
  have hlog : 40 ≤ Real.log R := by have := Real.log_nonneg hd; linarith
  obtain ⟨hlo, hhi⟩ := manuscript_seed_radius_bounds hR hlog
  have h2 : 2 ≤ R := hlo.trans hhi
  have heq : (64 / Real.log 2) * (d * Real.log R) = 64 * (d * Real.log R / Real.log 2) := by ring
  rw [heq] at hnum
  linarith

/-- Fully constructed symmetric reduction under the single logarithmic scale. -/
theorem exists_symmetric_generators_of_log_scale (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hscale : 100000000 * (Real.log d + 1) ≤ Real.log R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d) :
    ∃ B : Finset G, B ⊆ S ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧ Subgroup.closure (B : Set G) = ⊤ ∧
      (B.card : ℝ) ≤ 2 * d * Real.log R / Real.log 2 ∧
      ∀ n : ℕ, wordBall B n ⊆ wordBall S n :=
  exists_symmetric_generators_of_polynomial_growth S hsym hgen (by linarith) hvol
    (generator_reduction_scale_of_log hR hd hscale)

/-- The reduction preserves both actual hypotheses for constructing the analytic seed. -/
theorem exists_reduced_generators_preserving_seed_inputs (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hscale : 100000000 * (Real.log d + 1) ≤ Real.log R)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R ^ (0.4 : ℝ)⌋₊) :
    ∃ B : Finset G, B ⊆ S ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧ Subgroup.closure (B : Set G) = ⊤ ∧
      (B.card : ℝ) ≤ 2 * d * Real.log R / Real.log 2 ∧
      ((wordBall B ⌊R⌋₊).card : ℝ) ≤ R ^ d ∧
      (∃ g : G, g ∉ wordBall B ⌊R ^ (0.4 : ℝ)⌋₊) ∧
      ∀ n : ℕ, wordBall B n ⊆ wordBall S n := by
  obtain ⟨B, hBS, hsymB, hgenB, hcard, hballs⟩ :=
    exists_symmetric_generators_of_log_scale S hsym hgen hR hd hscale hvol
  refine ⟨B, hBS, hsymB, hgenB, hcard, ?_, ?_, hballs⟩
  · have hle : ((wordBall B ⌊R⌋₊).card : ℝ) ≤ (wordBall S ⌊R⌋₊).card := by
      exact_mod_cast Finset.card_le_card (hballs ⌊R⌋₊)
    exact hle.trans hvol
  · obtain ⟨g, hg⟩ := hproper
    exact ⟨g, fun h => hg (hballs _ h)⟩

end Vtlean.Finitary
