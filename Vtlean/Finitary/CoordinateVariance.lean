import Vtlean.Finitary.TerminalCovariance
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Variance lower bounds in finitely many orthonormal directions

Finite coordinate sums avoid assuming that the ambient Hilbert space is finite
dimensional. Retained energy is an explicit hypothesis: constructing a family
with that energy is the separate compression problem.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

noncomputable def coordinateMoment (b : ι → E) (p : PMF Ω) (f : Ω → E) : ℝ :=
  ∑ j, ∫ x, ⟪b j, f x⟫_ℝ ^ 2 ∂p.toMeasure

noncomputable def coordinateEnergy (b : ι → E) (A : E →L[ℝ] E) : ℝ :=
  ∑ j, ⟪A (b j), b j⟫_ℝ

theorem coordinateEnergy_secondMoment (b : ι → E) (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    coordinateEnergy b (pmfSecondMoment p f) = coordinateMoment b p f := by
  simp [coordinateEnergy, coordinateMoment, pmfSecondMoment_inner p hp]

omit [CompleteSpace E] in
theorem coordinateMoment_eq_integral (b : ι → E) (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    coordinateMoment b p f = ∫ x, ∑ j, ⟪b j, f x⟫_ℝ ^ 2 ∂p.toMeasure := by
  exact (integral_finsetSum _ (fun j _ => PMF.integrable_of_finite_support hp _)).symm

omit [CompleteSpace E] in
/-- Bessel's inequality keeps the bound independent of the number of coordinates. -/
theorem coordinateMoment_le_of_norm_bound (b : ι → E) (hb : Orthonormal ℝ b)
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) (C : ℝ)
    (hf : ∀ x ∈ p.support, ‖f x‖ ^ 2 ≤ C) : coordinateMoment b p f ≤ C := by
  rw [coordinateMoment_eq_integral b p hp]
  apply integral_le_of_support_bound p hp
  intro x hx
  have h := hb.sum_inner_products_le (s := Finset.univ) (f x)
  have h' : (∑ j, ⟪b j, f x⟫_ℝ ^ 2) ≤ ‖f x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using h
  exact h'.trans (hf x hx)

/-- Centering decreases the sum of directional second moments. -/
theorem coordinateMoment_centered_le (b : ι → E) (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    coordinateMoment b p (fun x => f x - ∫ y, f y ∂p.toMeasure) ≤ coordinateMoment b p f := by
  exact Finset.sum_le_sum (fun j _ => centered_inner_secondMoment_le p hp f (b j))

omit [CompleteSpace E] in
/-- A reverse squared triangle estimate sufficient for the manuscript's constants. -/
theorem coordinateMoment_add_lower (b : ι → E) (p : PMF Ω) (hp : p.support.Finite) (f h : Ω → E) :
    (2 / 3 : ℝ) * coordinateMoment b p f - 2 * coordinateMoment b p h ≤
      coordinateMoment b p (fun x => f x + h x) := by
  have hi (q : Ω → ℝ) : Integrable q p.toMeasure := PMF.integrable_of_finite_support hp q
  have hdir (j : ι) : (2 / 3 : ℝ) * (∫ x, ⟪b j, f x⟫_ℝ ^ 2 ∂p.toMeasure) -
      2 * (∫ x, ⟪b j, h x⟫_ℝ ^ 2 ∂p.toMeasure) ≤ ∫ x, ⟪b j, f x + h x⟫_ℝ ^ 2 ∂p.toMeasure := by
    calc (2 / 3 : ℝ) * (∫ x, ⟪b j, f x⟫_ℝ ^ 2 ∂p.toMeasure) -
          2 * (∫ x, ⟪b j, h x⟫_ℝ ^ 2 ∂p.toMeasure)
        = ∫ x, (2 / 3 : ℝ) * ⟪b j, f x⟫_ℝ ^ 2 - 2 * ⟪b j, h x⟫_ℝ ^ 2 ∂p.toMeasure := by
          rw [integral_sub (hi _) (hi _)]; simp [integral_const_mul]
      _ ≤ _ := by
        apply integral_mono (hi _) (hi _)
        intro x
        dsimp only
        rw [inner_add_right]
        nlinarith [sq_nonneg (⟪b j, f x⟫_ℝ + 3 * ⟪b j, h x⟫_ℝ)]
  simpa only [coordinateMoment, Finset.sum_sub_distrib, ← Finset.mul_sum] using
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hdir j)

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Exact innovation covariance yields a dimension-free projected variance lower bound. -/
theorem innovation_coordinate_variance_lower (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (b : ι → E) (hb : Orthonormal ℝ b) :
    (n : ℝ) * (coordinateEnergy b (averagedWalkEnergy ρ S hS k n) - ‖orbitAverage ρ S k - k‖ ^ 2) ≤
      coordinateMoment b (innovationWalk ρ S hS k n) InnovationState.accumulated := by
  have hid := congrArg (coordinateEnergy b) (innovationCovariance_add_driftEnergy ρ S hS k n)
  simp only [coordinateEnergy, add_apply, inner_add_left, Finset.sum_add_distrib,
    sum_apply, sum_inner, smul_apply, real_inner_smul_left, ← Finset.mul_sum] at hid
  rw [Finset.sum_comm] at hid
  have hsum : (∑ i ∈ Finset.range n, coordinateMoment b (generatorWalk S hS i 1)
      (fun g => ρ g (orbitAverage ρ S k - k))) ≤ (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 := by
    calc (∑ i ∈ Finset.range n, coordinateMoment b (generatorWalk S hS i 1)
          (fun g => ρ g (orbitAverage ρ S k - k)))
        ≤ ∑ _i ∈ Finset.range n, ‖orbitAverage ρ S k - k‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => coordinateMoment_le_of_norm_bound b hb _
            (generatorWalk_support_finite S hS i 1) _ _ (fun g _ => by rw [LinearIsometryEquiv.norm_map]))
      _ = _ := by simp
  have hM : (∑ j, ⟪innovationCovariance ρ S hS k n (b j), b j⟫_ℝ) =
      coordinateMoment b (innovationWalk ρ S hS k n) InnovationState.accumulated :=
    coordinateEnergy_secondMoment b _ (innovationWalk_support_finite ρ S hS k n) _
  rw [hM] at hid
  simp only [pmfSecondMoment_inner _ (generatorWalk_support_finite S hS _ 1)] at hid
  change _ + (∑ i ∈ Finset.range n, coordinateMoment b (generatorWalk S hS i 1)
    (fun g => ρ g (orbitAverage ρ S k - k))) = (n : ℝ) * coordinateEnergy b _ at hid
  nlinarith

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- The total centered drift variance has no factor equal to the family size. -/
theorem drift_coordinate_variance_upper (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (b : ι → E) (hb : Orthonormal ℝ b) :
    coordinateMoment b (innovationWalk ρ S hS k n) (fun z => innovationDrift ρ k z -
      ∫ w, innovationDrift ρ k w ∂(innovationWalk ρ S hS k n).toMeasure) ≤
      (n : ℝ) ^ 2 * ‖orbitAverage ρ S k - k‖ ^ 2 := by
  apply (coordinateMoment_centered_le b _ (innovationWalk_support_finite ρ S hS k n) _).trans
  apply coordinateMoment_le_of_norm_bound b hb _ (innovationWalk_support_finite ρ S hS k n)
  intro z hz
  have h := pow_le_pow_left₀ (norm_nonneg _) (innovationDrift_norm_le ρ S hS k n z hz) 2
  simpa [mul_pow] using h

/-- Lower terminal variance in any finite orthonormal family, prior to compression inputs. -/
theorem terminal_coordinate_variance_lower (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (b : ι → E) (hb : Orthonormal ℝ b) :
    (2 / 3 : ℝ) * (n : ℝ) * (coordinateEnergy b (averagedWalkEnergy ρ S hS k n) -
      ‖orbitAverage ρ S k - k‖ ^ 2) - 2 * (n : ℝ) ^ 2 * ‖orbitAverage ρ S k - k‖ ^ 2 ≤
      coordinateEnergy b (walkCovariance ρ S hS n k) := by
  have hZ : coordinateEnergy b (walkCovariance ρ S hS n k) =
      coordinateMoment b (innovationWalk ρ S hS k n)
        (fun z => centeredOrbit ρ S hS n k z.position) := by
    unfold coordinateEnergy coordinateMoment
    apply Finset.sum_congr rfl
    intro j _
    rw [walkCovariance, pmfSecondMoment_inner _ (generatorWalk_support_finite S hS n 1),
      innovationWalk_position_integral ρ S hS k n (fun g => ⟪b j, centeredOrbit ρ S hS n k g⟫_ℝ ^ 2)]
  rw [hZ]
  have hsum := coordinateMoment_add_lower b (innovationWalk ρ S hS k n)
    (innovationWalk_support_finite ρ S hS k n) InnovationState.accumulated
    (fun z => innovationDrift ρ k z - ∫ w, innovationDrift ρ k w ∂(innovationWalk ρ S hS k n).toMeasure)
  have hm := innovation_coordinate_variance_lower ρ S hS k n b hb
  have hd := drift_coordinate_variance_upper ρ S hS k n b hb
  have he : (fun z : InnovationState G E => z.accumulated + (innovationDrift ρ k z -
      ∫ w, innovationDrift ρ k w ∂(innovationWalk ρ S hS k n).toMeasure)) =
      (fun z => centeredOrbit ρ S hS n k z.position) :=
    funext (fun z => (centeredOrbit_eq_innovation_add_drift ρ S hS k n z).symm)
  rw [he] at hsum
  linarith

/-- A convenient numerical specialization of the lower bound. The retained-energy
hypothesis remains explicit until compression supplies the orthonormal family. -/
theorem terminal_coordinate_variance_half (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (b : ι → E) (hb : Orthonormal ℝ b)
    (hretained : (4 / 5 : ℝ) + ‖orbitAverage ρ S k - k‖ ^ 2 ≤
      coordinateEnergy b (averagedWalkEnergy ρ S hS k n))
    (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ (1 / 60 : ℝ)) :
    (n : ℝ) / 2 ≤ coordinateEnergy b (walkCovariance ρ S hS n k) := by
  have h := terminal_coordinate_variance_lower ρ S hS k n b hb
  have he := mul_le_mul_of_nonneg_left hretained (show 0 ≤ (n : ℝ) by positivity)
  have hd := mul_le_mul_of_nonneg_left hdrift (show 0 ≤ (n : ℝ) by positivity)
  nlinarith

end Vtlean.Finitary
