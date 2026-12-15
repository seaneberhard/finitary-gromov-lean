import Vtlean.Finitary.CoordinateVariance
import Vtlean.Finitary.Variance

/-!
# Extracting large coefficient range from walk variance

The probability law is the actual product walk and the extracted point is
proved to lie in the word ball. Retained energy is still an explicit input;
this module does not assert that compression has constructed the directions.
-/

namespace Vtlean.Finitary

open MeasureTheory
open scoped InnerProductSpace Pointwise

section FinitePMF
variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype ι] [Nonempty ι]

/-- The earlier finite-coordinate extraction lemma applied to a finite-support PMF. -/
theorem exists_large_pmf_coordinate (p : PMF Ω) (hp : p.support.Finite) (f : ι → Ω → ℝ)
    (center : ι → ℝ) {a : ℝ}
    (hvariance : (Fintype.card ι : ℝ) * a ≤
      ∑ j, ∫ x, (f j x - ∫ y, f j y ∂p.toMeasure) ^ 2 ∂p.toMeasure) :
    ∃ j x, x ∈ p.support ∧ a ≤ (f j x - center j) ^ 2 := by
  classical
  let T := hp.toFinset
  let w : T → ℝ := fun x => (p x).toReal
  have hint (q : Ω → ℝ) : (∫ x, q x ∂p.toMeasure) = ∑ x : T, w x * q x := by
    rw [PMF.integral_eq_sum_of_support_subset (s := T) (by simp [T])]
    simpa only [w, smul_eq_mul] using (Finset.sum_coe_sort T (fun x => (p x).toReal * q x)).symm
  have hw : ∑ x : T, w x = 1 := by
    simpa using (hint (fun _ => 1)).symm
  have hmean (j : ι) : finiteMean w (fun x : T => f j x) = ∫ x, f j x ∂p.toMeasure :=
    (hint (f j)).symm
  have hvar (j : ι) : finiteVariance w (fun x : T => f j x) =
      ∫ x, (f j x - ∫ y, f j y ∂p.toMeasure) ^ 2 ∂p.toMeasure := by
    rw [finiteVariance, hmean]
    exact (hint (fun x => (f j x - ∫ y, f j y ∂p.toMeasure) ^ 2)).symm
  obtain ⟨j, x, _, hx⟩ := exists_large_coordinate w (fun j (x : T) => f j x)
    (fun _ => ENNReal.toReal_nonneg) hw center
    (by simpa only [hvar] using hvariance)
  exact ⟨j, x, hp.mem_toFinset.mp x.property, hx⟩

end FinitePMF

variable {G : Type*} [Group G] [DecidableEq G]

/-- The product walk is supported in the genuine word ball at its running time. -/
theorem generatorWalk_support_wordBall (S : Finset G) (hS : S.Nonempty) (n : ℕ) :
    (generatorWalk S hS n 1).support ⊆ (wordBall S n : Set G) := by
  induction n with
  | zero => simp [generatorWalk]
  | succ n ih =>
      intro g hg
      rw [generatorWalk, PMF.mem_support_bind_iff] at hg
      obtain ⟨x, hx, hg⟩ := hg
      rw [PMF.mem_support_map_iff] at hg
      obtain ⟨s, hs, rfl⟩ := hg
      have hs' : s ∈ S := by simpa using hs
      exact wordBall_mul_mem S (ih hx) (by
        change s ∈ insert 1 S ^ 1
        rw [pow_one]
        exact Finset.mem_insert_of_mem hs')

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype ι] [Nonempty ι]

/-- Terminal coordinate variance produces a large coefficient displacement in `B_S(n)`. -/
theorem exists_large_walk_coefficient (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (b : ι → E) (center : ι → ℝ) {a : ℝ}
    (hvariance : (Fintype.card ι : ℝ) * a ≤ coordinateEnergy b (walkCovariance ρ S hS n k)) :
    ∃ j g, g ∈ wordBall S n ∧ a ≤ (coefficientMap ρ k (b j) g - center j) ^ 2 := by
  have hv : (Fintype.card ι : ℝ) * a ≤
      ∑ j, ∫ g, (⟪b j, ρ g k⟫_ℝ - ∫ x, ⟪b j, ρ x k⟫_ℝ ∂(generatorWalk S hS n 1).toMeasure) ^ 2
        ∂(generatorWalk S hS n 1).toMeasure := by
    simpa only [coordinateEnergy, walkCovariance_inner_variance] using hvariance
  obtain ⟨j, g, hg, hlarge⟩ := exists_large_pmf_coordinate (generatorWalk S hS n 1)
    (generatorWalk_support_finite S hS n 1) (fun j g => ⟪b j, ρ g k⟫_ℝ) center hv
  exact ⟨j, g, generatorWalk_support_wordBall S hS n hg, hlarge⟩

omit [DecidableEq G] [Nonempty ι] in
/-- Averaged coordinate energy is exactly the time average of its pointwise energy. -/
theorem coordinateEnergy_averaged_eq (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (b : ι → E) :
    coordinateEnergy b (averagedWalkEnergy ρ S hS k n) = (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ∫ g, coordinateEnergy b (walkEnergyAt ρ S hS k g)
        ∂(generatorWalk S hS i 1).toMeasure := by
  simp only [coordinateEnergy, averagedWalkEnergy, smul_apply, sum_apply,
    real_inner_smul_left, sum_inner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [pmfIntegral_inner _ (generatorWalk_support_finite S hS i 1)]
  exact (integral_finsetSum _ (fun j _ =>
    PMF.integrable_of_finite_support (generatorWalk_support_finite S hS i 1) _)).symm

omit [Nonempty ι] in
/-- A retained-energy bound throughout the word ball also holds for the time average. -/
theorem coordinateEnergy_averaged_lower_of_ball (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (hn : 0 < n) (b : ι → E) (a : ℝ)
    (hretained : ∀ g ∈ wordBall S n, a ≤ coordinateEnergy b (walkEnergyAt ρ S hS k g)) :
    a ≤ coordinateEnergy b (averagedWalkEnergy ρ S hS k n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmean (i : ℕ) (hi : i ∈ Finset.range n) :
      a ≤ ∫ g, coordinateEnergy b (walkEnergyAt ρ S hS k g) ∂(generatorWalk S hS i 1).toMeasure := by
    have h := integral_le_of_support_bound (generatorWalk S hS i 1)
      (generatorWalk_support_finite S hS i 1)
      (fun g => -coordinateEnergy b (walkEnergyAt ρ S hS k g)) (-a) (fun g hg => by
        exact neg_le_neg (hretained g (wordBall_mono S (by simpa using (Finset.mem_range.mp hi).le)
          (generatorWalk_support_wordBall S hS i hg))))
    rw [integral_neg] at h
    linarith
  rw [coordinateEnergy_averaged_eq]
  have hsum := Finset.sum_le_sum (fun i hi => hmean i hi)
  have hscaled := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  simpa [hn'] using hscaled

/-- The integer-radius large-range estimate from explicit retained-energy and drift bounds. -/
theorem exists_large_walk_coefficient_of_retained_energy (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (b : ι → E) (hb : Orthonormal ℝ b)
    (hretained : (4 / 5 : ℝ) + ‖orbitAverage ρ S k - k‖ ^ 2 ≤
      coordinateEnergy b (averagedWalkEnergy ρ S hS k n))
    (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ (1 / 60 : ℝ)) :
    ∃ j g, ‖b j‖ = 1 ∧ g ∈ wordBall S n ∧
      (n : ℝ) / (2 * Fintype.card ι) ≤
        (coefficientMap ρ k (b j) g - coefficientMap ρ k (b j) 1) ^ 2 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨j, g, hg, hlarge⟩ := exists_large_walk_coefficient ρ S hS k n b
    (fun j => coefficientMap ρ k (b j) 1)
    (a := (n : ℝ) / (2 * Fintype.card ι)) (by
      have h := terminal_coordinate_variance_half ρ S hS k n b hb hretained hdrift
      have he : (Fintype.card ι : ℝ) * ((n : ℝ) / (2 * Fintype.card ι)) = (n : ℝ) / 2 := by field_simp
      rw [he]
      exact h)
  exact ⟨j, g, hb.norm_eq_one j, hg, hlarge⟩

/-- The same estimate at a real radius, with the manuscript's square-root constant. -/
theorem exists_large_walk_coefficient_real_radius (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) {L : ℝ} (hL : 2 ≤ L) (b : ι → E) (hb : Orthonormal ℝ b)
    (hretained : (4 / 5 : ℝ) + ‖orbitAverage ρ S k - k‖ ^ 2 ≤
      coordinateEnergy b (averagedWalkEnergy ρ S hS k ⌊L⌋₊))
    (hdrift : (⌊L⌋₊ : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ (1 / 60 : ℝ)) :
    ∃ j g, ‖b j‖ = 1 ∧ g ∈ wordBall S ⌊L⌋₊ ∧
      Real.sqrt (L / (4 * Fintype.card ι)) ≤
        |coefficientMap ρ k (b j) g - coefficientMap ρ k (b j) 1| := by
  obtain ⟨j, g, hj, hg, hlarge⟩ :=
    exists_large_walk_coefficient_of_retained_energy ρ S hS k ⌊L⌋₊ b hb hretained hdrift
  refine ⟨j, g, hj, hg, ?_⟩
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hfloor : L / 2 ≤ (⌊L⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one L
    linarith
  have hscale : L / (4 * Fintype.card ι) ≤ (⌊L⌋₊ : ℝ) / (2 * Fintype.card ι) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hfloor hc.le]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨abs_nonneg _, by simpa only [sq_abs] using hscale.trans hlarge⟩

end Vtlean.Finitary
