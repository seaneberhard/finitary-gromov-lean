import Vtlean.Finitary.DirectionalEntropy
import Vtlean.Finitary.CenteredEnergy

/-!
# Covariance of the actual first-step branch law

The conditional branch at terminal time `n+1` is the walk with `n` remaining
steps started at the fixed generator. Its centered covariance is the conjugate
of `B_n`; its second moment about the unconditional mean adds the branch mean
rank-one operator.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [Group G] [CompleteSpace E] in
/-- Second moments respect change of variables in the actual finitely supported law. -/
theorem pmfSecondMoment_map_finite (p : PMF G) (hp : p.support.Finite)
    (f : G → G) (v : G → E) :
    pmfSecondMoment (p.map f) v = pmfSecondMoment p (fun g => v (f g)) := by
  exact integral_map_finite p hp f (fun g => rankOne ℝ (v g) (v g))

/-- Branch mean at terminal time `n+1`, relative to the unconditional mean. -/
noncomputable def walkBranchMean (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (n : ℕ) (k : E) (s : G) : E :=
  ρ s ((orbitAverage ρ S ^ n) k) - (orbitAverage ρ S ^ (n + 1)) k

theorem walkBranchMean_eq_integral (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) (s : G) :
    walkBranchMean ρ S n k s =
      ∫ g, centeredOrbit ρ S hS (n + 1) k g ∂(generatorWalk S hS n s).toMeasure :=
  (centeredOrbit_branch_mean ρ S hS n k s).symm

/-- Exact pointwise decomposition after fixing the first group element. -/
theorem centeredOrbit_left_translate (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) (s g : G) :
    centeredOrbit ρ S hS (n + 1) k (s * g) =
      ρ s (centeredOrbit ρ S hS n k g) + walkBranchMean ρ S n k s := by
  simp only [centeredOrbit_eq, walkBranchMean, map_sub, map_mul]
  change ρ s (ρ g k) - (orbitAverage ρ S ^ (n + 1)) k = _
  abel

/-- The second moment about the unconditional mean has the covariance-plus-mean form. -/
theorem walkBranch_secondMoment (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) (s : G) :
    pmfSecondMoment (generatorWalk S hS n s) (centeredOrbit ρ S hS (n + 1) k) =
      operatorConjugation (ρ s) (walkCovariance ρ S hS n k) +
        rankOne ℝ (walkBranchMean ρ S n k s) (walkBranchMean ρ S n k s) := by
  rw [generatorWalk_eq_map_left S hS n s, pmfSecondMoment_map_finite _
    (generatorWalk_support_finite S hS n 1)]
  have he : (fun g => centeredOrbit ρ S hS (n + 1) k (s * g)) =
      (fun g => ρ s (centeredOrbit ρ S hS n k g) + walkBranchMean ρ S n k s) :=
    funext (centeredOrbit_left_translate ρ S hS n k s)
  have hm : (∫ g, ρ s (centeredOrbit ρ S hS n k g)
      ∂(generatorWalk S hS n 1).toMeasure) = 0 := by
    calc (∫ g, ρ s (centeredOrbit ρ S hS n k g) ∂(generatorWalk S hS n 1).toMeasure)
        = ρ s (∫ g, centeredOrbit ρ S hS n k g ∂(generatorWalk S hS n 1).toMeasure) :=
          (ρ s).toLinearIsometry.integral_comp_comm _
      _ = 0 := by rw [centeredOrbit_mean_zero, map_zero]
  rw [he, pmfSecondMoment_add_const_of_mean_zero _ (generatorWalk_support_finite S hS n 1) _ hm,
    pmfSecondMoment_isometry]
  rfl

/-- Centering at the branch's own mean leaves exactly the transported covariance. -/
theorem walkBranch_centered_covariance (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) (s : G) :
    pmfSecondMoment (generatorWalk S hS n s)
        (fun g => centeredOrbit ρ S hS (n + 1) k g - walkBranchMean ρ S n k s) =
      operatorConjugation (ρ s) (walkCovariance ρ S hS n k) := by
  rw [walkBranchMean_eq_integral ρ S hS n k s, pmfSecondMoment_centered _ (generatorWalk_support_finite S hS n s),
    walkBranch_secondMoment, ← walkBranchMean_eq_integral ρ S hS n k s]
  abel

/-- Scalar second moments have exactly the two terms used in the directional KL estimate. -/
theorem walkBranch_coefficient_secondMoment (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k v : E) (s : G) :
    (∫ g, ⟪v, centeredOrbit ρ S hS (n + 1) k g⟫_ℝ ^ 2
      ∂(generatorWalk S hS n s).toMeasure) =
      ⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k) v, v⟫_ℝ +
        ⟪v, walkBranchMean ρ S n k s⟫_ℝ ^ 2 := by
  rw [← pmfSecondMoment_inner _ (generatorWalk_support_finite S hS n s), walkBranch_secondMoment]
  simp [rankOne_apply, inner_add_right, real_inner_smul_right, real_inner_comm, pow_two]

end Vtlean.Finitary
