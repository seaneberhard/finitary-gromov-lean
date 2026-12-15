import Vtlean.Finitary.GeneralGaussianInformation
import Vtlean.Finitary.GeneralGaussianEntropyIntrinsic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # Actual continuous Gaussian information in a real Hilbert space

The joint law and the KL definition have no basis parameter. Orthonormal
reconstruction transports both joint law and marginal product, and invariance
under measurable equivalences gives the intrinsic entropy identity.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- KL divergence of finite measures is invariant under a measurable equivalence. -/
theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  apply le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable)
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  simpa only [MeasurableEquiv.map_symm_map] using h

variable {ι E Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The intrinsic joint law is defined by actual independent Gaussian sampling. -/
noncomputable def hilbertGaussianJointMeasure (μ : Measure Ω) (u : Ω → E) : Measure (E × E) :=
  (μ.prod (stdGaussian E)).map (fun z => (u z.1, z.2 + u z.1))

/-- The intrinsic joint law is an actual probability measure. -/
theorem isProbabilityMeasure_hilbertGaussianJointMeasure
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → E) (hu : Measurable u) :
    IsProbabilityMeasure (hilbertGaussianJointMeasure μ u) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

/-- The intrinsic joint law has precisely the actual centre marginal. -/
theorem hilbertGaussianJointMeasure_map_fst
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → E) (hu : Measurable u) :
    (hilbertGaussianJointMeasure μ u).map Prod.fst = μ.map u := by
  rw [hilbertGaussianJointMeasure, Measure.map_map measurable_fst (by fun_prop)]
  change (μ.prod (stdGaussian E)).map (u ∘ Prod.fst) = μ.map u
  rw [← Measure.map_map hu measurable_fst]
  simp

/-- The intrinsic joint law has precisely the actual independent-noise marginal. -/
theorem hilbertGaussianJointMeasure_map_snd
    (μ : Measure Ω) (u : Ω → E) (hu : Measurable u) :
    (hilbertGaussianJointMeasure μ u).map Prod.snd =
      (μ.prod (stdGaussian E)).map (fun z => z.2 + u z.1) := by
  rw [hilbertGaussianJointMeasure, Measure.map_map measurable_snd (by fun_prop)]
  rfl

/-- Orthonormal reconstruction transports the entire actual joint law. -/
theorem generalGaussianCentreJointMeasure_map_orthonormal
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    (generalGaussianCentreJointMeasure μ (fun a i => b.repr (u a) i)).map
      (Prod.map (fun x => ∑ i, x i • b i) (fun x => ∑ i, x i • b i)) =
        hilbertGaussianJointMeasure μ u := by
  classical
  let B : (ι → ℝ) → E := fun x => ∑ i, x i • b i
  have hB : Measurable B := by unfold B; fun_prop
  have hc : Measurable (fun a i => b.repr (u a) i) := by fun_prop
  rw [generalGaussianCentreJointMeasure_eq_map_independent μ _ hc,
    hilbertGaussianJointMeasure, stdGaussian_eq_map_pi_orthonormalBasis b]
  have hm := Measure.map_prod_map μ (Measure.pi (fun _ : ι => gaussianReal 0 1))
    measurable_id hB
  rw [Measure.map_id] at hm
  rw [hm, Measure.map_map (hB.prodMap hB) (by fun_prop),
    Measure.map_map (by fun_prop) (measurable_id.prodMap hB)]
  congr 1
  funext ⟨a, x⟩
  simp only [Function.comp_apply, Prod.map, id_eq, B, Pi.add_apply,
    add_smul, Finset.sum_add_distrib, b.sum_repr]

/-- Orthonormal reconstruction also transports the actual product of marginals. -/
theorem generalGaussian_marginal_product_map_orthonormal
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    (((μ.map (fun a i => b.repr (u a) i)).prod
      (generalGaussianMeasure μ (fun a i => b.repr (u a) i))).map
        (Prod.map (fun x => ∑ i, x i • b i) (fun x => ∑ i, x i • b i))) =
      (μ.map u).prod ((μ.prod (stdGaussian E)).map (fun z => z.2 + u z.1)) := by
  classical
  let B : (ι → ℝ) → E := fun x => ∑ i, x i • b i
  have hB : Measurable B := by unfold B; fun_prop
  have hc : Measurable (fun a i => b.repr (u a) i) := by fun_prop
  let := isProbabilityMeasure_generalGaussianMeasure μ (fun a i => b.repr (u a) i) hc
  rw [← Measure.map_prod_map _ _ hB hB, generalGaussianMeasure_map_orthonormal b μ u hu]
  have hcentre : (μ.map (fun a i => b.repr (u a) i)).map B = μ.map u := by
    rw [Measure.map_map hB hc]
    congr 1
    funext a
    exact b.sum_repr (u a)
  rw [hcentre]

/-- Continuous Hilbert-space information is KL of the actual joint law against
the actual centre and observation marginal product, with no basis parameter. -/
noncomputable def hilbertGaussianMutualInformation (μ : Measure Ω) (u : Ω → E) : ENNReal :=
  InformationTheory.klDiv (hilbertGaussianJointMeasure μ u)
    ((μ.map u).prod ((μ.prod (stdGaussian E)).map (fun z => z.2 + u z.1)))

/-- The intrinsic information reference is exactly the product of its joint marginals. -/
theorem hilbertGaussianMutualInformation_eq_joint_klDiv
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → E) (hu : Measurable u) :
    hilbertGaussianMutualInformation μ u = InformationTheory.klDiv (hilbertGaussianJointMeasure μ u)
      (((hilbertGaussianJointMeasure μ u).map Prod.fst).prod
        ((hilbertGaussianJointMeasure μ u).map Prod.snd)) := by
  rw [hilbertGaussianJointMeasure_map_fst μ u hu, hilbertGaussianJointMeasure_map_snd μ u hu]
  rfl

/-- Actual intrinsic information agrees with actual coordinate information. -/
theorem hilbertGaussianMutualInformation_eq_coordinates
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) :
    hilbertGaussianMutualInformation μ u =
      generalGaussianMutualInformation μ (fun a i => b.repr (u a) i) := by
  classical
  let e := (b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (ι → ℝ)).symm).symm
  let B : (ι → ℝ) → E := fun x => ∑ i, x i • b i
  have hsum : B = e := by
    funext x
    exact b.sum_repr_symm (WithLp.toLp 2 x)
  have hT : (e.prodCongr e : ((ι → ℝ) × (ι → ℝ)) → E × E) = Prod.map B B := by
    funext ⟨x, y⟩
    simp only [hsum]
    rfl
  let c : Ω → ι → ℝ := fun a i => b.repr (u a) i
  have hc : Measurable c := by unfold c; fun_prop
  let : IsProbabilityMeasure (μ.map c) := Measure.isProbabilityMeasure_map hc.aemeasurable
  let : IsProbabilityMeasure (generalGaussianCentreJointMeasure μ c) :=
    isProbabilityMeasure_generalGaussianJointMeasure (μ.map c) id measurable_id
  let := isProbabilityMeasure_generalGaussianMeasure μ c hc
  have h := klDiv_map_measurableEquiv (e.prodCongr e)
    (generalGaussianCentreJointMeasure μ c) ((μ.map c).prod (generalGaussianMeasure μ c))
  rw [hT, generalGaussianCentreJointMeasure_map_orthonormal b μ u hu,
    generalGaussian_marginal_product_map_orthonormal b μ u hu] at h
  exact h

/-- The continuous intrinsic information is genuinely finite under a squared norm budget. -/
theorem hilbertGaussianMutualInformation_ne_top
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) : hilbertGaussianMutualInformation μ u ≠ ⊤ := by
  rw [hilbertGaussianMutualInformation_eq_coordinates b μ u hu]
  exact generalGaussianMutualInformation_ne_top μ _ (by fun_prop) M hM0
    (orthonormal_generalGaussian_coord_budget b μ u M hM)

/-- The actual intrinsic information is the intrinsic-volume entropy excess,
with actual Hilbert-space dimension and proved finite KL divergence. -/
theorem hilbertGaussianMutualInformation_toReal_eq_entropy_sub
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) :
    (hilbertGaussianMutualInformation μ u).toReal = orthonormalGeneralGaussianEntropy b μ u -
      (Module.finrank ℝ E : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) := by
  rw [hilbertGaussianMutualInformation_eq_coordinates b μ u hu,
    generalGaussianMutualInformation_toReal_eq_entropy_sub μ _ (by fun_prop) M hM0
      (orthonormal_generalGaussian_coord_budget b μ u M hM),
    orthonormalGeneralGaussianEntropy_eq, Module.finrank_eq_card_basis b.toBasis]

/-- The full intrinsic KL identity includes its finiteness, including dimension zero. -/
theorem hilbertGaussianMutualInformation_eq_entropy_sub
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ M) :
    hilbertGaussianMutualInformation μ u = ENNReal.ofReal (orthonormalGeneralGaussianEntropy b μ u -
      (Module.finrank ℝ E : ℝ) / 2 * (1 + Real.log (2 * Real.pi))) := by
  rw [← hilbertGaussianMutualInformation_toReal_eq_entropy_sub b μ u hu M hM0 hM,
    ENNReal.ofReal_toReal (hilbertGaussianMutualInformation_ne_top b μ u hu M hM0 hM)]

/-- Ordinary almost-everywhere boundedness supplies all moment and finiteness
inputs to the actual intrinsic continuous-information identity. -/
theorem hilbertGaussianMutualInformation_of_bounded
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (B : ℝ) (hB : ∀ᵐ a ∂μ, ‖u a‖ ≤ B) :
    hilbertGaussianMutualInformation μ u ≠ ⊤ ∧
      (hilbertGaussianMutualInformation μ u).toReal = orthonormalGeneralGaussianEntropy b μ u -
        (Module.finrank ℝ E : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) := by
  have hM : ∀ᵐ a ∂μ, ‖u a‖ ^ 2 ≤ B ^ 2 :=
    hB.mono fun _a ha => pow_le_pow_left₀ (norm_nonneg _) ha 2
  exact ⟨hilbertGaussianMutualInformation_ne_top b μ u hu (B ^ 2) (sq_nonneg B) hM,
    hilbertGaussianMutualInformation_toReal_eq_entropy_sub b μ u hu (B ^ 2) (sq_nonneg B) hM⟩

end Vtlean.Finitary
