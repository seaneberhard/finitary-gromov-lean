import Vtlean.Finitary.OperatorBallCover
import Vtlean.Finitary.SingleCollisionReal

/-! # Quantitative operator-norm pigeonhole

The cover and its dimension-squared cardinality are proved internally.
The remaining hypotheses concern ball volumes and the scalar Milnor/leakage budgets.
-/

namespace Vtlean.Finitary

/-- An explicit exponential volume margin dominates the fixed cover cardinality. -/
theorem fixed_cover_card_lt_of_exp_growth {D n : ℕ} {K d : ℝ}
    (hd : 0 < d) (hD : (D : ℝ) ≤ K * d)
    (hvol : Real.exp ((K ^ 2 * Real.log 2001 + 1) * d ^ 2) ≤ (n : ℝ)) :
    2001 ^ (D ^ 2) < n := by
  have hlog : 0 ≤ Real.log 2001 := Real.log_nonneg (by norm_num)
  have hsq : (D : ℝ) ^ 2 ≤ (K * d) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg D) hD 2
  have hexp : (D : ℝ) ^ 2 * Real.log 2001 <
      (K ^ 2 * Real.log 2001 + 1) * d ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsq hlog
    nlinarith [sq_pos_of_pos hd]
  have hpow : ((2001 ^ (D ^ 2) : ℕ) : ℝ) =
      Real.exp ((D : ℝ) ^ 2 * Real.log 2001) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h := Real.exp_nat_mul (Real.log 2001) (D ^ 2)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2001)] at h
    simpa only [Nat.cast_pow] using h.symm
  have hlt := (Real.exp_lt_exp.mpr hexp).trans_le hvol
  rw [← hpow] at hlt
  exact_mod_cast hlt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Type*} [Group G] [DecidableEq G]

/-- A ball larger than `2001^(dim U)^2` produces nontrivial contracting normal generators. -/
theorem exists_nontrivial_normal_generators_of_dimension_bound (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {L R δ : ℝ} {m : ℕ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hcard : 2001 ^ ((Module.finrank ℝ U) ^ 2) < (wordBall S ⌊L⌋₊).card)
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hmL : (m : ℝ) ≤ L) (hrad : (m : ℝ) * ((m : ℝ) + 2 * L + 1) ≤ R)
    (hvol : (wordBall S ⌊R⌋₊).card < 2 ^ m) (hsmall : 4 * L * δ ≤ 0.008) :
    ∃ V : Finset G, (∀ v ∈ V, v⁻¹ ∈ V) ∧ V ⊆ wordBall S ⌊4 * L⌋₊ ∧
      (Subgroup.closure (V : Set G)).Normal ∧ Subgroup.closure (V : Set G) ≠ ⊥ ∧
      ∀ v ∈ V, representationDisplacement ρ U v ≤ 0.01 := by
  obtain ⟨C, hC, _, hcover⟩ := exists_fixed_operator_ball_cover (E := U)
  exact exists_nontrivial_normal_generators_unit_ball_cover ρ U S hsym hgen C hL hδ
    hcover (hC.trans_lt hcard) hleak hmL hrad hvol hsmall

/-- The analytic package's `40000 d` dimension bound gives an explicit `exp(C d²)` threshold. -/
theorem exists_nontrivial_normal_generators_of_exponential_volume
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (U : Submodule ℝ E) [FiniteDimensional ℝ U] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {L R δ d : ℝ} {m : ℕ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hdim : (Module.finrank ℝ U : ℝ) ≤ 40000 * d)
    (hcard : Real.exp (((40000 : ℝ) ^ 2 * Real.log 2001 + 1) * d ^ 2) ≤
      ((wordBall S ⌊L⌋₊).card : ℝ))
    (hleak : ∀ s ∈ S, ‖projectionLeakage U (orthogonalOperator (ρ s))‖ ≤ δ)
    (hmL : (m : ℝ) ≤ L) (hrad : (m : ℝ) * ((m : ℝ) + 2 * L + 1) ≤ R)
    (hvol : (wordBall S ⌊R⌋₊).card < 2 ^ m) (hsmall : 4 * L * δ ≤ 0.008) :
    ∃ V : Finset G, (∀ v ∈ V, v⁻¹ ∈ V) ∧ V ⊆ wordBall S ⌊4 * L⌋₊ ∧
      (Subgroup.closure (V : Set G)).Normal ∧ Subgroup.closure (V : Set G) ≠ ⊥ ∧
      ∀ v ∈ V, representationDisplacement ρ U v ≤ 0.01 :=
  exists_nontrivial_normal_generators_of_dimension_bound ρ U S hsym hgen hL hδ
    (fixed_cover_card_lt_of_exp_growth hd hdim hcard) hleak hmL hrad hvol hsmall

end Vtlean.Finitary
