import Vtlean.Finitary.GeometricTopSpace
import Vtlean.Finitary.TerminalCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Selecting a geometric covariance window and controlling its moments

The small adjacent ratio is selected from the endpoint norm budget.
Throughout that window, the actual Cesàro energy and terminal covariance
are controlled by the selected geometric covariance norm.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

/-- If every adjacent ratio exceeded `K`, the endpoint would exceed `K^n`
times the starting value. No monotonicity assumption is needed. -/
theorem exists_adjacent_ratio_le (f : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    {n : ℕ} (hn : 0 < n) (hend : f n ≤ K ^ n * f 0) :
    ∃ i < n, f (i + 1) ≤ K * f i := by
  by_contra h
  have hstep (i : ℕ) (hi : i < n) : K * f i < f (i + 1) := by
    exact lt_of_not_ge (fun hh => h ⟨i, hi, hh⟩)
  have hiter (i : ℕ) (hi : i ≤ n) : K ^ i * f 0 ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc K ^ (i + 1) * f 0 = K * (K ^ i * f 0) := by rw [pow_succ]; ring
        _ ≤ K * f i := mul_le_mul_of_nonneg_left (ih (by omega)) hK
        _ ≤ f (i + 1) := (hstep i (by omega)).le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh : K ^ (m + 1) * f 0 < f (m + 1) := by
    calc K ^ (m + 1) * f 0 = K * (K ^ m * f 0) := by rw [pow_succ]; ring
      _ ≤ K * f m := mul_le_mul_of_nonneg_left (hiter m (by omega)) hK
      _ < f (m + 1) := hstep m (by omega)
  exact (not_lt_of_ge hend) hh

/-- The real positive root supplies the exact multiplicative budget. -/
theorem covariance_window_root_pow {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : 0 < n) :
    (B ^ (1 / (n : ℝ))) ^ n = B := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]
  simp [hn0]

/-- An endpoint budget `B` selects an adjacent ratio at most `B^(1/n)`. -/
theorem exists_adjacent_root_ratio_le (f : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    {n : ℕ} (hn : 0 < n) (hstart : B⁻¹ ≤ f 0) (hend : f n ≤ 1) :
    ∃ i < n, f (i + 1) ≤ B ^ (1 / (n : ℝ)) * f i := by
  apply exists_adjacent_ratio_le f (Real.rpow_nonneg hB.le _) hn
  rw [covariance_window_root_pow hB hn]
  have h := mul_le_mul_of_nonneg_left hstart hB.le
  rw [mul_inv_cancel₀ hB.ne'] at h
  exact hend.trans h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A quadratic upper bound controls the norm of a positive compact operator. -/
theorem positive_compact_norm_le_of_quadratic (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hc : IsCompactOperator A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : E, ⟪A v, v⟫_ℝ ≤ C * ‖v‖ ^ 2) : ‖A‖ ≤ C := by
  by_cases hzero : ‖A‖ = 0
  · rwa [hzero]
  have hn : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  obtain ⟨v, hv, he⟩ := exists_unit_eigenvector A (positive_compact_hasEigenvalue_norm A hA hc hn)
  have h := hbound v
  simpa only [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] using h

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Choose an actual adjacent geometric-covariance window from its endpoint budget. -/
theorem geometricWalkEnergy_exists_window (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (time : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B)
    (hstart : B⁻¹ ≤ ‖geometricWalkEnergy ρ S hS k (time 0)‖)
    (hend : 1 ≤ time n) :
    ∃ i < n, ‖geometricWalkEnergy ρ S hS k (time (i + 1))‖ ≤
      B ^ (1 / (n : ℝ)) * ‖geometricWalkEnergy ρ S hS k (time i)‖ :=
  exists_adjacent_root_ratio_le (fun i => ‖geometricWalkEnergy ρ S hS k (time i)‖) hB hn hstart
    (geometricWalkEnergy_norm_le_one ρ S hS k henergy hend)

/-- The proved positive-operator comparison implies the Cesàro norm comparison. -/
theorem averagedWalkEnergy_norm_le_geometric (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {m : ℕ} (hm : 2 ≤ m) :
    ‖averagedWalkEnergy ρ S hS k m‖ ≤ 4 * ‖geometricWalkEnergy ρ S hS k (m : ℝ)‖ := by
  apply positive_compact_norm_le_of_quadratic _ (averagedWalkEnergy_positive ρ S hS k m)
    (isCompactOperator_of_finiteDimensional_range _
      (averagedWalkEnergy_finiteDimensional_range ρ S hS k m)) (by positivity)
  intro v
  have h := (ContinuousLinearMap.le_def.mp (geometricWalkEnergy_ge_cesaro ρ S hS k hm)).inner_nonneg_left v
  simp only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left] at h
  have hnorm := inner_apply_le_opNorm_sq (geometricWalkEnergy ρ S hS k (m : ℝ)) v
  nlinarith

/-- A Cesàro lower bound propagates to every earlier real geometric time. -/
theorem geometricWalkEnergy_norm_ge_cesaro_at_earlier_time (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {m : ℕ} (hm : 2 ≤ m)
    {t : ℝ} (ht : 1 ≤ t) (htm : t ≤ (m : ℝ)) :
    ‖averagedWalkEnergy ρ S hS k m‖ / 4 ≤ ‖geometricWalkEnergy ρ S hS k t‖ := by
  have h := (averagedWalkEnergy_norm_le_geometric ρ S hS k hm).trans
    (mul_le_mul_of_nonneg_left (geometricWalkEnergy_norm_antitone ρ S hS k ht htm)
      (by norm_num : (0 : ℝ) ≤ 4))
  linarith

/-- Every integer time above the lower window endpoint obeys the same energy bound. -/
theorem averagedWalkEnergy_norm_le_in_window (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {lo hi K : ℝ} (hlo : 1 ≤ lo)
    (hwindow : ‖geometricWalkEnergy ρ S hS k lo‖ ≤ K * ‖geometricWalkEnergy ρ S hS k hi‖)
    {m : ℕ} (hm : 2 ≤ m) (hml : lo ≤ (m : ℝ)) :
    ‖averagedWalkEnergy ρ S hS k m‖ ≤ 4 * K * ‖geometricWalkEnergy ρ S hS k hi‖ := by
  have hmono := geometricWalkEnergy_norm_antitone ρ S hS k hlo hml
  have h := mul_le_mul_of_nonneg_left (hmono.trans hwindow) (by norm_num : (0 : ℝ) ≤ 4)
  exact (averagedWalkEnergy_norm_le_geometric ρ S hS k hm).trans (h.trans_eq (by ring))

/-- The actual terminal covariance has the uniform window bound, with the drift term explicit. -/
theorem walkCovariance_norm_le_in_window (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {lo hi K ε : ℝ}
    (hlo : 1 ≤ lo) (hK : 0 ≤ K)
    (hwindow : ‖geometricWalkEnergy ρ S hS k lo‖ ≤ K * ‖geometricWalkEnergy ρ S hS k hi‖)
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2)
    {m : ℕ} (hm : 2 ≤ m) (hml : lo ≤ (m : ℝ)) :
    ‖walkCovariance ρ S hS m k‖ ≤
      8 * (m : ℝ) * K * ‖geometricWalkEnergy ρ S hS k hi‖ + (m : ℝ) ^ 2 * ε := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  apply positive_compact_norm_le_of_quadratic _ (walkCovariance_positive ρ S hS m k)
    (isCompactOperator_of_finiteDimensional_range _
      (walkCovariance_finiteDimensional_range ρ S hS m k)) (by positivity)
  intro v
  have hcov := walkCovariance_terminal_seed_quadratic ρ S hS k v m hξ
  have hJ := inner_apply_le_opNorm_sq (averagedWalkEnergy ρ S hS k m) v
  have hn := averagedWalkEnergy_norm_le_in_window ρ S hS k hlo hwindow hm hml
  have hJn := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖v‖)
  have hscaled := mul_le_mul_of_nonneg_left (hJ.trans hJn) (by positivity : 0 ≤ 2 * (m : ℝ))
  nlinarith

/-- Absorbing only the explicitly bounded drift term gives `9m K λ`. -/
theorem walkCovariance_norm_le_in_window_absorbed (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {lo hi K ε : ℝ}
    (hlo : 1 ≤ lo) (hK : 0 ≤ K)
    (hwindow : ‖geometricWalkEnergy ρ S hS k lo‖ ≤ K * ‖geometricWalkEnergy ρ S hS k hi‖)
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2)
    {m : ℕ} (hm : 2 ≤ m) (hml : lo ≤ (m : ℝ))
    (hsmall : (m : ℝ) * ε ≤ K * ‖geometricWalkEnergy ρ S hS k hi‖) :
    ‖walkCovariance ρ S hS m k‖ ≤ 9 * (m : ℝ) * K * ‖geometricWalkEnergy ρ S hS k hi‖ := by
  have h := walkCovariance_norm_le_in_window ρ S hS k hlo hK hwindow hξ hm hml
  have hmul := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) m)
  nlinarith

end Vtlean.Finitary
