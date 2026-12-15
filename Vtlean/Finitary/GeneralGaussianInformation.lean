import Vtlean.Finitary.GeneralGaussianJointKL
import Vtlean.Finitary.GeneralGaussianFiniteApproximation

/-! # Continuous information between a centre and its noisy observation

Information is the actual mathlib KL divergence of the actual joint law
against its actual marginal product, with finiteness proved for bounded laws.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Smoothing the centre pushforward gives precisely the original noisy law. -/
theorem generalGaussianMeasure_map_centres
    (μ : Measure Ω) (u : Ω → ι → ℝ) (hu : Measurable u) :
    generalGaussianMeasure (μ.map u) id = generalGaussianMeasure μ u := by
  unfold generalGaussianMeasure
  simp_rw [generalGaussianDensity_map μ u hu id measurable_id]
  rfl

/-- A centre budget transfers to its genuine law. -/
theorem generalGaussian_coord_budget_map
    (μ : Measure Ω) (u : Ω → ι → ℝ) (hu : Measurable u) (M : ℝ)
    (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    ∀ᵐ x ∂μ.map u, ∀ j, x j ^ 2 ≤ M := by
  exact (ae_map_iff hu.aemeasurable (by measurability)).2 hM

/-- The actual joint law of the centre vector and its noisy observation. -/
noncomputable def generalGaussianCentreJointMeasure (μ : Measure Ω) (u : Ω → ι → ℝ) :
    Measure ((ι → ℝ) × (ι → ℝ)) :=
  generalGaussianJointMeasure (μ.map u) id

/-- The centre joint law is genuine independent-noise sampling with the centre
vector retained, irrespective of atoms, boundedness or moments. -/
theorem generalGaussianCentreJointMeasure_eq_map_independent
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    generalGaussianCentreJointMeasure μ u =
      (μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))).map
        (fun z => (u z.1, z.2 + u z.1)) := by
  let : IsProbabilityMeasure (μ.map u) := Measure.isProbabilityMeasure_map hu.aemeasurable
  have hprod : (μ.map u).prod (Measure.pi (fun _ : ι => gaussianReal 0 1)) =
      (μ.prod (Measure.pi (fun _ : ι => gaussianReal 0 1))).map
        (fun z => (u z.1, z.2)) := by
    have hm := Measure.map_prod_map μ (Measure.pi (fun _ : ι => gaussianReal 0 1))
      hu (measurable_id : Measurable (id : (ι → ℝ) → (ι → ℝ)))
    rw [Measure.map_id] at hm
    have heq : Prod.map u (id : (ι → ℝ) → (ι → ℝ)) =
        (fun z : Ω × (ι → ℝ) => (u z.1, z.2)) := by
      funext ⟨a, x⟩
      rfl
    rwa [heq] at hm
  rw [generalGaussianCentreJointMeasure,
    generalGaussianJointMeasure_eq_map_independent (μ.map u) id measurable_id,
    hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The first marginal is exactly the law of the actual centre vector. -/
theorem generalGaussianCentreJointMeasure_map_fst
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    (generalGaussianCentreJointMeasure μ u).map Prod.fst = μ.map u := by
  let : IsProbabilityMeasure (μ.map u) := Measure.isProbabilityMeasure_map hu.aemeasurable
  exact generalGaussianJointMeasure_map_fst (μ.map u) id measurable_id

/-- The second marginal is exactly the actual Gaussian smoothing measure. -/
theorem generalGaussianCentreJointMeasure_map_snd
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    (generalGaussianCentreJointMeasure μ u).map Prod.snd = generalGaussianMeasure μ u := by
  let : IsProbabilityMeasure (μ.map u) := Measure.isProbabilityMeasure_map hu.aemeasurable
  rw [generalGaussianCentreJointMeasure,
    generalGaussianJointMeasure_map_snd (μ.map u) id measurable_id,
    generalGaussianMeasure_map_centres μ u hu]

/-- Continuous mutual information uses measure KL, with no substitution of
the discrete Shannon-entropy expression from the finite probability library. -/
noncomputable def generalGaussianMutualInformation (μ : Measure Ω) (u : Ω → ι → ℝ) : ENNReal :=
  InformationTheory.klDiv (generalGaussianCentreJointMeasure μ u)
    ((μ.map u).prod (generalGaussianMeasure μ u))

/-- The reference in the information definition is the actual joint marginal product. -/
theorem generalGaussianMutualInformation_eq_joint_klDiv
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u) :
    generalGaussianMutualInformation μ u =
      InformationTheory.klDiv (generalGaussianCentreJointMeasure μ u)
        (((generalGaussianCentreJointMeasure μ u).map Prod.fst).prod
          ((generalGaussianCentreJointMeasure μ u).map Prod.snd)) := by
  rw [generalGaussianCentreJointMeasure_map_fst μ u hu,
    generalGaussianCentreJointMeasure_map_snd μ u hu]
  rfl

/-- Continuous mutual information is genuinely finite for general bounded centres. -/
theorem generalGaussianMutualInformation_ne_top
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    generalGaussianMutualInformation μ u ≠ ⊤ := by
  let : IsProbabilityMeasure (μ.map u) := Measure.isProbabilityMeasure_map hu.aemeasurable
  rw [generalGaussianMutualInformation, generalGaussianCentreJointMeasure,
    ← generalGaussianMeasure_map_centres μ u hu]
  exact generalGaussianJoint_klDiv_ne_top (μ.map u) id measurable_id M hM0
    (generalGaussian_coord_budget_map μ u hu M hM)

/-- The genuine continuous information equals the actual entropy excess in real values. -/
theorem generalGaussianMutualInformation_toReal_eq_entropy_sub
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    (generalGaussianMutualInformation μ u).toReal = generalGaussianEntropy μ u -
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) := by
  let : IsProbabilityMeasure (μ.map u) := Measure.isProbabilityMeasure_map hu.aemeasurable
  have h := generalGaussianJoint_klDiv_toReal_eq_entropy_sub (μ.map u) id measurable_id M hM0
    (generalGaussian_coord_budget_map μ u hu M hM)
  rw [generalGaussianMeasure_map_centres μ u hu,
    generalGaussianEntropy_map μ u hu id measurable_id] at h
  exact h

/-- Full extended-real continuous information is the finite Gaussian entropy excess. -/
theorem generalGaussianMutualInformation_eq_entropy_sub
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (hu : Measurable u)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ᵐ a ∂μ, ∀ j, u a j ^ 2 ≤ M) :
    generalGaussianMutualInformation μ u = ENNReal.ofReal (generalGaussianEntropy μ u -
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi))) := by
  rw [← generalGaussianMutualInformation_toReal_eq_entropy_sub μ u hu M hM0 hM,
    ENNReal.ofReal_toReal (generalGaussianMutualInformation_ne_top μ u hu M hM0 hM)]

end Vtlean.Finitary
