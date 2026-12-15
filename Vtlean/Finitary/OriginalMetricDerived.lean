import Vtlean.Finitary.OriginalMetricContraction
import Vtlean.Finitary.PolycyclicDerivedQuotient

/-! # The original-metric derived lemma, including its actual polycyclic quotient -/

open scoped commutatorElement

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite generation of every genuine intermediate derived level follows
from the original-metric construction, rather than a quotient assumption. -/
theorem original_metric_derived_levels_fg (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S A : Finset G)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hgenS : Subgroup.closure (S : Set G) = ⊤)
    (hsymA : ∀ a ∈ A, a⁻¹ ∈ A) (hnormalA : (Subgroup.closure (A : Set G)).Normal)
    {L R m ℓ W : ℕ} (hA : A ⊆ wordBall S L)
    (hlength : 4 ^ ℓ * (L + m) ≤ W) (hrad : m * (m + 4 * W + 1) ≤ R)
    (hvol : (wordBall S R).card < 2 ^ m)
    {δ τ ν : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hν : 0 ≤ ν)
    (herror : 6 * ((W + m : ℕ) : ℝ) * δ ≤ ν)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hcontract : ∀ a ∈ A, representationDisplacement ρ U a ≤ τ) :
    ∀ i ≤ ℓ, (derivedSeries (Subgroup.closure (A : Set G)) i).FG := by
  intro i hi
  obtain ⟨B, hB, _, _, _⟩ := exists_iterated_original_metric_generators ρ U S A
    hsymS hgenS hsymA hnormalA hA hlength hrad hvol hδ hτ hν herror hleak hcontract i hi
  exact subgroup_fg_of_injective_image _ _ Subtype.val_injective ⟨B, hB⟩

/-- Flooring the real radii preserves every original-metric Milnor budget. -/
theorem original_metric_floor_budgets {w W R δ : ℝ} {m ℓ : ℕ}
    (hw : 0 ≤ w) (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hlength : (4 : ℝ) ^ ℓ * (w + (m : ℝ)) ≤ W)
    (hrad : (m : ℝ) * ((m : ℝ) + 4 * W + 1) ≤ R) :
    4 ^ ℓ * (⌊w⌋₊ + m) ≤ ⌊W⌋₊ ∧
      m * (m + 4 * ⌊W⌋₊ + 1) ≤ ⌊R⌋₊ ∧
      6 * ((⌊W⌋₊ + m : ℕ) : ℝ) * δ ≤ 6 * δ * (W + (m : ℝ)) := by
  have hfw := Nat.floor_le hw
  have hfW := Nat.floor_le hW
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.le_floor
    push_cast
    have hadd : (⌊w⌋₊ : ℝ) + (m : ℝ) ≤ w + (m : ℝ) := by linarith
    have hstep := mul_le_mul_of_nonneg_left hadd (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) ℓ)
    exact hstep.trans hlength
  · apply Nat.le_floor
    push_cast
    exact (mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) + 4 * (⌊W⌋₊ : ℝ) + 1 ≤
      (m : ℝ) + 4 * W + 1) (Nat.cast_nonneg m)).trans hrad
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right hfW hδ]

/-- The manuscript original-metric derived lemma at literal floored balls.
It constructs every intermediate generating set, terminal contracted entries,
ambient normality, and polycyclicity of the genuine quotient. -/
theorem exists_original_metric_derived_package (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S A : Finset G)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hgenS : Subgroup.closure (S : Set G) = ⊤)
    (hsymA : ∀ a ∈ A, a⁻¹ ∈ A) (hnormalA : (Subgroup.closure (A : Set G)).Normal)
    {w W R δ : ℝ} {m ℓ : ℕ} (hℓ : 0 < ℓ) (hw : 0 ≤ w) (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hA : A ⊆ wordBall S ⌊w⌋₊)
    (hlength : (4 : ℝ) ^ ℓ * (w + (m : ℝ)) ≤ W)
    (hrad : (m : ℝ) * ((m : ℝ) + 4 * W + 1) ≤ R)
    (hvol : (wordBall S ⌊R⌋₊).card < 2 ^ m)
    (hsmall : 6 * δ * (W + (m : ℝ)) ≤ 0.0625)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hcontract : ∀ a ∈ A, representationDisplacement ρ U a ≤ 0.01) :
    let N := Subgroup.closure (A : Set G)
    let ν := 6 * δ * (W + (m : ℝ))
    (∀ i ≤ ℓ, ∃ B : Finset G,
      Subgroup.closure (B : Set G) = (derivedSeries N i).map N.subtype ∧
      (∀ b ∈ B, b⁻¹ ∈ B) ∧ B ⊆ wordBall S ⌊W⌋₊ ∧
      ∀ b ∈ B, representationDisplacement ρ U b ≤ 0.25 * (0.04 : ℝ) ^ (2 ^ i) + 2 * ν) ∧
    IsPolycyclic (N ⧸ derivedSeries N ℓ) ∧
    ∃ B : Finset G,
      Subgroup.closure (B : Set G) = (derivedSeries N ℓ).map N.subtype ∧
      (Subgroup.closure (B : Set G)).Normal ∧
      (∀ b ∈ B, b⁻¹ ∈ B) ∧ B ⊆ wordBall S ⌊W⌋₊ ∧
      ∀ b ∈ B, ∃ a ∈ wordBall S ⌊W⌋₊, ∃ c ∈ wordBall S ⌊W⌋₊,
        ∃ g ∈ wordBall S (m - 1), b = g * ⁅a, c⁆ * g⁻¹ ∧
          representationDisplacement ρ U a ≤ 0.25 * (0.04 : ℝ) ^ (2 ^ (ℓ - 1)) + 2 * ν ∧
          representationDisplacement ρ U c ≤ 0.25 * (0.04 : ℝ) ^ (2 ^ (ℓ - 1)) + 2 * ν := by
  dsimp only
  obtain ⟨hlength', hrad', herror⟩ := original_metric_floor_budgets hw hW hδ hlength hrad
  have hν : 0 ≤ 6 * δ * (W + (m : ℝ)) := by positivity
  have hτ : (0 : ℝ) ≤ 0.01 := by norm_num
  have hfg := original_metric_derived_levels_fg ρ U S A hsymS hgenS hsymA hnormalA
    hA hlength' hrad' hvol hδ hτ hν herror hleak hcontract
  refine ⟨?_, derived_quotient_polycyclic _ ℓ hfg, ?_⟩
  · intro i hi
    obtain ⟨B, hB, hsymB, hshort, hcontractB⟩ := exists_iterated_original_metric_generators ρ U S A
      hsymS hgenS hsymA hnormalA hA hlength' hrad' hvol hδ hτ hν herror hleak hcontract i hi
    have hw' := originalDerivedRadius_uniform hlength' hi
    refine ⟨B, hB, hsymB, fun b hb => wordBall_mono S (by omega) (hshort hb), ?_⟩
    intro b hb
    have hbound := (hcontractB b hb).trans (derivedContraction_bound hτ hν hsmall i)
    norm_num at hbound ⊢
    exact hbound
  · obtain ⟨B, hB, hsymB, hshort, hwitness⟩ :=
      exists_original_metric_generators_with_contracted_entries ρ U S A
        hsymS hgenS hsymA hnormalA hℓ hA hlength' hrad' hvol hδ hτ hν hsmall
        herror hleak hcontract
    refine ⟨B, hB, ?_, hsymB, hshort, ?_⟩
    · rw [hB]; exact mapped_derivedSeries_normal _ hnormalA ℓ
    · intro b hb
      obtain ⟨a, ha, c, hc, g, hg, hbg, haτ, hcτ⟩ := hwitness b hb
      norm_num at haτ hcτ ⊢
      exact ⟨a, ha, c, hc, g, hg, hbg, haτ, hcτ⟩

end Vtlean.Finitary
