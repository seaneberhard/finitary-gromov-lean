import Vtlean.Finitary.GaussianSampling

/-! # Gaussian entropy cover bounds in orthonormal coordinates -/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι E α Κ : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate squared distance is intrinsic squared Hilbert distance. -/
theorem orthonormal_coordinates_sq_distance (b : OrthonormalBasis ι ℝ E) (x y : E) :
    ∑ i, (b.repr x i - b.repr y i) ^ 2 = ‖x - y‖ ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq (b.repr (x - y))
  rw [b.repr.norm_map] at h
  simpa only [map_sub, PiLp.sub_apply] using h.symm

/-- The finite-mixture cover estimate applies to actual Hilbert-space balls
in any orthonormal coordinates. -/
theorem finitePMFGaussianEntropy_orthonormal_cover
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype Κ] [Nonempty Κ]
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (v : Κ → E) (r : ℝ)
    (hcover : ∀ a ∈ p.support, ∃ k, ‖u a - v k‖ ≤ r) :
    0 ≤ finitePMFGaussianEntropy p hp (fun a i => b.repr (u a) i) -
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ∧
    finitePMFGaussianEntropy p hp (fun a i => b.repr (u a) i) -
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  apply finitePMFGaussianEntropy_of_cover p hp _ (fun k i => b.repr (v k) i) r
  intro a ha
  obtain ⟨k, hk⟩ := hcover a ha
  refine ⟨k, ?_⟩
  rw [orthonormal_coordinates_sq_distance]
  exact pow_le_pow_left₀ (norm_nonneg _) hk 2

/-- Reconstructing orthonormal coordinates of a smoothed PMF gives independent
standard Gaussian smoothing in the Hilbert space itself. -/
theorem finitePMFGaussianMeasure_map_orthonormal
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (hu : Measurable u) :
    (finitePMFGaussianMeasure p hp (fun a i => b.repr (u a) i)).map
      (fun x => ∑ i, x i • b i) =
    (p.toMeasure.prod (stdGaussian E)).map (fun z => z.2 + u z.1) := by
  classical
  let B : (ι → ℝ) → E := fun x => ∑ i, x i • b i
  have hB : Measurable B := by unfold B; fun_prop
  have hc : Measurable (fun a i => b.repr (u a) i) := by fun_prop
  rw [finitePMFGaussianMeasure_eq_map_independent p hp _ hc,
    stdGaussian_eq_map_pi_orthonormalBasis b]
  change (Measure.map (fun z : α × (ι → ℝ) => z.2 + fun i => b.repr (u z.1) i)
    (p.toMeasure.prod (Measure.pi (fun _ : ι => gaussianReal 0 1)))).map B = _
  have hm := Measure.map_prod_map p.toMeasure
    (Measure.pi (fun _ : ι => gaussianReal 0 1)) measurable_id hB
  rw [Measure.map_id] at hm
  have hT : Measurable (fun z : α × E => z.2 + u z.1) := by fun_prop
  rw [hm, Measure.map_map hB (by fun_prop),
    Measure.map_map hT
      (measurable_id.prodMap hB)]
  congr 1
  funext z
  simp only [Function.comp_apply, B, Pi.add_apply,
    add_smul, Finset.sum_add_distrib, b.sum_repr]
  rfl

end Vtlean.Finitary
