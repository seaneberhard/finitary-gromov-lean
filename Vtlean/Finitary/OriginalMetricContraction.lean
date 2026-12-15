import Vtlean.Finitary.OriginalMetricMilnor
import Vtlean.Finitary.DerivedContraction

/-! # Quadratic contraction with original-metric derived generators -/

open scoped commutatorElement

namespace Vtlean.Finitary

/-- The original-metric recurrence adds a bounded ambient conjugator at each step. -/
def originalDerivedRadius (L m : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => 4 * originalDerivedRadius L m i + 2 * m

/-- The cumulative word cost has base four, independent of the Milnor depth. -/
theorem originalDerivedRadius_bound (L m i : ℕ) :
    originalDerivedRadius L m i + m ≤ 4 ^ i * (L + m) := by
  induction i with
  | zero => simp [originalDerivedRadius]
  | succ i ih => simp only [originalDerivedRadius, pow_succ]; nlinarith

/-- One terminal length budget bounds every previous generator and conjugator radius. -/
theorem originalDerivedRadius_uniform {L m ℓ W i : ℕ}
    (hlength : 4 ^ ℓ * (L + m) ≤ W) (hi : i ≤ ℓ) :
    originalDerivedRadius L m i + m ≤ W := by
  apply (originalDerivedRadius_bound L m i).trans
  exact (Nat.mul_le_mul_right (L + m) (Nat.pow_le_pow_right (by omega) hi)).trans hlength

variable {G : Type*} [Group G] [DecidableEq G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One original-metric derived step preserves the exact subgroup and bounded
ambient conjugators while following the actual displacement recurrence. -/
theorem exists_original_metric_contracting_step (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S A : Finset G)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hgenS : Subgroup.closure (S : Set G) = ⊤)
    (hnormalA : (Subgroup.closure (A : Set G)).Normal) {L R m : ℕ}
    (hA : A ⊆ wordBall S L) (hrad : m * (m + 4 * L + 1) ≤ R)
    (hvol : (wordBall S R).card < 2 ^ m) {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hcontract : ∀ a ∈ A, representationDisplacement ρ U a ≤ τ) :
    ∃ B : Finset G,
      Subgroup.closure (B : Set G) =
        ⁅Subgroup.closure (A : Set G), Subgroup.closure (A : Set G)⁆ ∧
      (∀ b ∈ B, b⁻¹ ∈ B) ∧ B ⊆ wordBall S (4 * L + 2 * m) ∧
      (∀ b ∈ B, ∃ a ∈ A, ∃ c ∈ A, ∃ g ∈ wordBall S (m - 1),
        b = g * ⁅a, c⁆ * g⁻¹) ∧
      ∀ b ∈ B, representationDisplacement ρ U b ≤
        2 * τ ^ 2 + 2 * ((L + L + (m - 1) : ℕ) : ℝ) * δ := by
  obtain ⟨B, _, hclosure, hsymB, hshort, hw⟩ :=
    generalized_milnor_derived_original_metric S A hsymS hgenS hnormalA hA hrad hvol
  refine ⟨B, hclosure, hsymB, fun b hb => wordBall_mono S (by omega) (hshort hb), hw, ?_⟩
  intro b hb
  obtain ⟨a, ha, c, hc, g, hg, rfl⟩ := hw b hb
  exact representation_commutator_squaring_le ρ U S hsymS hδ hτ hleak
    (hA ha) (hA hc) hg (hcontract a ha) (hcontract c hc)

omit [DecidableEq G] in
/-- All derived levels of a normal subgroup remain normal in the original group. -/
theorem mapped_derivedSeries_normal (N : Subgroup G) (hnormal : N.Normal) (i : ℕ) :
    ((derivedSeries N i).map N.subtype).Normal := by
  induction i with
  | zero => simpa only [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype] using hnormal
  | succ i ih =>
      rw [derivedSeries_succ, Subgroup.map_commutator]
      let := ih
      infer_instance

/-- The radius budget controls the actual recurrence error uniformly. -/
theorem original_metric_recurrence_error {L m ℓ W i : ℕ} {δ ν : ℝ}
    (hlength : 4 ^ ℓ * (L + m) ≤ W) (hi : i ≤ ℓ) (hδ : 0 ≤ δ)
    (herror : 6 * ((W + m : ℕ) : ℝ) * δ ≤ ν) :
    2 * ((originalDerivedRadius L m i + originalDerivedRadius L m i + (m - 1) : ℕ) : ℝ) * δ ≤ ν := by
  have hw := originalDerivedRadius_uniform hlength hi
  have hn : 2 * (originalDerivedRadius L m i + originalDerivedRadius L m i + (m - 1)) ≤
      6 * (W + m) := by omega
  have hc : (2 : ℝ) * ((originalDerivedRadius L m i + originalDerivedRadius L m i + (m - 1) : ℕ) : ℝ) ≤
      6 * ((W + m : ℕ) : ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right hc hδ).trans herror

/-- Every actual derived level has symmetric generators with the base-four
original word radius and the genuine quadratic contraction envelope. -/
theorem exists_iterated_original_metric_generators (ρ : G →* E ≃ₗᵢ[ℝ] E)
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
    ∀ i ≤ ℓ, ∃ B : Finset G,
      Subgroup.closure (B : Set G) =
        (derivedSeries (Subgroup.closure (A : Set G)) i).map (Subgroup.closure (A : Set G)).subtype ∧
      (∀ b ∈ B, b⁻¹ ∈ B) ∧ B ⊆ wordBall S (originalDerivedRadius L m i) ∧
      ∀ b ∈ B, representationDisplacement ρ U b ≤ derivedContraction τ ν i := by
  intro i
  induction i with
  | zero =>
      intro _
      refine ⟨A, ?_, hsymA, ?_, hcontract⟩
      · simp only [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      · simpa only [originalDerivedRadius] using hA
  | succ i ih =>
      intro hi
      obtain ⟨B, hB, hsymB, hshortB, hcontractB⟩ := ih (by omega)
      have hnormalB : (Subgroup.closure (B : Set G)).Normal := by
        rw [hB]
        exact mapped_derivedSeries_normal _ hnormalA i
      have hw := originalDerivedRadius_uniform hlength (show i ≤ ℓ by omega)
      have hrad' : m * (m + 4 * originalDerivedRadius L m i + 1) ≤ R :=
        (Nat.mul_le_mul_left m (by omega)).trans hrad
      obtain ⟨C, hC, hsymC, hshortC, _, hcontractC⟩ :=
        exists_original_metric_contracting_step ρ U S B hsymS hgenS hnormalB hshortB
          hrad' hvol hδ (derivedContraction_nonneg hτ hν i) hleak hcontractB
      refine ⟨C, ?_, hsymC, hshortC, ?_⟩
      · rw [hC, hB, derivedSeries_succ, Subgroup.map_commutator]
      · intro c hc
        have hb := hcontractC c hc
        have he := original_metric_recurrence_error hlength (show i ≤ ℓ by omega) hδ herror
        change representationDisplacement ρ U c ≤ 2 * (derivedContraction τ ν i) ^ 2 + ν
        linarith

/-- The terminal generators retain their short original-metric conjugator and
contracted penultimate entries, as required for pointwise commutator locality. -/
theorem exists_original_metric_generators_with_contracted_entries (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S A : Finset G)
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hgenS : Subgroup.closure (S : Set G) = ⊤)
    (hsymA : ∀ a ∈ A, a⁻¹ ∈ A) (hnormalA : (Subgroup.closure (A : Set G)).Normal)
    {L R m ℓ W : ℕ} (hℓ : 0 < ℓ) (hA : A ⊆ wordBall S L)
    (hlength : 4 ^ ℓ * (L + m) ≤ W) (hrad : m * (m + 4 * W + 1) ≤ R)
    (hvol : (wordBall S R).card < 2 ^ m)
    {δ τ ν : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hν : 0 ≤ ν) (hνsmall : ν ≤ 0.0625)
    (herror : 6 * ((W + m : ℕ) : ℝ) * δ ≤ ν)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hcontract : ∀ a ∈ A, representationDisplacement ρ U a ≤ τ) :
    ∃ B : Finset G,
      Subgroup.closure (B : Set G) =
        (derivedSeries (Subgroup.closure (A : Set G)) ℓ).map (Subgroup.closure (A : Set G)).subtype ∧
      (∀ b ∈ B, b⁻¹ ∈ B) ∧ B ⊆ wordBall S W ∧
      ∀ b ∈ B, ∃ a ∈ wordBall S W, ∃ c ∈ wordBall S W,
        ∃ g ∈ wordBall S (m - 1), b = g * ⁅a, c⁆ * g⁻¹ ∧
          representationDisplacement ρ U a ≤ 0.25 * (4 * τ) ^ (2 ^ (ℓ - 1)) + 2 * ν ∧
          representationDisplacement ρ U c ≤ 0.25 * (4 * τ) ^ (2 ^ (ℓ - 1)) + 2 * ν := by
  have hi : ℓ - 1 < ℓ := by omega
  have heq : ℓ - 1 + 1 = ℓ := by omega
  obtain ⟨A', hA', hsymA', hshortA', hcontractA'⟩ :=
    exists_iterated_original_metric_generators ρ U S A hsymS hgenS hsymA hnormalA
      hA hlength hrad hvol hδ hτ hν herror hleak hcontract (ℓ - 1) (by omega)
  have hnormalA' : (Subgroup.closure (A' : Set G)).Normal := by
    rw [hA']; exact mapped_derivedSeries_normal _ hnormalA (ℓ - 1)
  have hw := originalDerivedRadius_uniform hlength (show ℓ - 1 ≤ ℓ by omega)
  have hrad' : m * (m + 4 * originalDerivedRadius L m (ℓ - 1) + 1) ≤ R :=
    (Nat.mul_le_mul_left m (by omega)).trans hrad
  obtain ⟨B, hB, hsymB, hshortB, hwitness, _⟩ :=
    exists_original_metric_contracting_step ρ U S A' hsymS hgenS hnormalA' hshortA'
      hrad' hvol hδ (derivedContraction_nonneg hτ hν (ℓ - 1)) hleak hcontractA'
  have hterminal := originalDerivedRadius_uniform hlength (le_refl ℓ)
  have hterminal' : originalDerivedRadius L m (ℓ - 1 + 1) ≤ W := by
    rw [heq]
    omega
  refine ⟨B, ?_, hsymB, ?_, ?_⟩
  · rw [hB, hA', ← Subgroup.map_commutator, ← derivedSeries_succ, heq]
  · intro b hb
    exact wordBall_mono S hterminal' (hshortB hb)
  · intro b hb
    obtain ⟨a, ha, c, hc, g, hg, hbg⟩ := hwitness b hb
    have hbound := derivedContraction_bound hτ hν hνsmall (ℓ - 1)
    exact ⟨a, wordBall_mono S (by omega) (hshortA' ha),
      c, wordBall_mono S (by omega) (hshortA' hc), g, hg, hbg,
      (hcontractA' a ha).trans hbound, (hcontractA' c hc).trans hbound⟩

end Vtlean.Finitary
