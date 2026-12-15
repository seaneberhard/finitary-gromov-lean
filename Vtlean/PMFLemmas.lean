import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# General `PMF` integral lemmas

General-purpose facts about integration against `PMF.toMeasure`, not specific to this
project's graph setting: integrability is automatic when the `PMF` has finite support, and
a Fubini/tower-property lemma for integrating over a `PMF.bind`.
-/

namespace PMF

open MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Any function is integrable against a `PMF` measure with finite support. -/
theorem integrable_of_finite_support {p : PMF α} (hp : p.support.Finite) (f : α → E) :
    Integrable f p.toMeasure := by
  rw [← restrict_toMeasure_support p]
  exact IntegrableOn.of_finite hp

/-- The integral of `f` against a finite-support `PMF` measure, as a `Finset.sum` over an
explicit finite superset `s` of the support. -/
theorem integral_eq_sum_of_support_subset {p : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) (f : α → E) :
    ∫ a, f a ∂p.toMeasure = ∑ a ∈ s, (p a).toReal • f a := by
  have hp : p.support.Finite := (s.finite_toSet).subset hs
  rw [integral_eq_tsum p f (integrable_of_finite_support hp f)]
  apply tsum_eq_sum
  intro a ha
  have : p a = 0 := by
    by_contra h
    exact ha (hs (by simpa [mem_support_iff] using h))
  simp [this]

/-- Fubini/tower property: integrating over a `PMF.bind` is the same as integrating the
inner integral over the outer distribution, when both `PMF`s have finite support. -/
theorem integral_bind (p : PMF α) (q : α → PMF β) (hp : p.support.Finite)
    (hq : ∀ a, (q a).support.Finite) (g : β → E) :
    ∫ b, g b ∂(p.bind q).toMeasure = ∫ a, (∫ b, g b ∂(q a).toMeasure) ∂p.toMeasure := by
  have hpq : (p.bind q).support.Finite := by
    rw [support_bind]; exact Set.Finite.biUnion hp (fun a _ => hq a)
  -- Step 1: rewrite both integrals as Finset.sums over `hp.toFinset` / `hpq.toFinset`.
  rw [integral_eq_sum_of_support_subset (s := hp.toFinset) (by intro a ha; simpa using ha),
    integral_eq_sum_of_support_subset (p := p.bind q) (s := hpq.toFinset)
      (by intro b hb; simpa using hb)]
  -- Step 2: expand `(p.bind q) b` as a finite sum over `hp.toFinset`.
  have hval : ∀ b, ((p.bind q) b).toReal
      = ∑ a ∈ hp.toFinset, (p a).toReal * ((q a) b).toReal := by
    intro b
    rw [bind_apply, ENNReal.tsum_toReal_eq (fun a => ne_of_lt
      (lt_of_le_of_lt (mul_le_mul' (PMF.coe_le_one p a) (PMF.coe_le_one (q a) b)) (by simp)))]
    simp_rw [ENNReal.toReal_mul]
    apply tsum_eq_sum
    intro a ha
    have : p a = 0 := by
      by_contra h
      exact ha (by simpa [mem_support_iff, Set.Finite.mem_toFinset] using h)
    simp [this]
  simp_rw [hval, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  simp_rw [mul_smul]
  rw [← Finset.smul_sum]
  have hsub : (q a).support ⊆ (hpq.toFinset : Set β) := by
    rw [Set.Finite.coe_toFinset, support_bind]
    exact Set.subset_biUnion_of_mem (u := fun a => (q a).support) (hp.mem_toFinset.mp ha)
  rw [integral_eq_sum_of_support_subset hsub g]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- Integration against a finite-support `PMF` commutes with the real-to-complex cast. -/
theorem integral_ofReal_comm {p : PMF α} (hp : p.support.Finite) (g : α → ℝ) :
    (∫ a, ((g a : ℂ)) ∂p.toMeasure) = ((∫ a, g a ∂p.toMeasure : ℝ) : ℂ) := by
  rw [integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp) (fun a => (g a : ℂ)),
    integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp) g, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]

/-- For `g : α → ℝ` nonnegative, the mass-weighted value of `g` at any single point `a` is
at most the integral of `g` against a finite-support `PMF`. -/
theorem mass_mul_le_integral_of_nonneg {p : PMF α} (hp : p.support.Finite) {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) (a : α) : (p a).toReal * g a ≤ ∫ x, g x ∂p.toMeasure := by
  rw [integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp) g]
  simp_rw [smul_eq_mul]
  by_cases ha : a ∈ hp.toFinset
  · exact Finset.single_le_sum (fun i _ => mul_nonneg ENNReal.toReal_nonneg (hg i)) ha
  · have hpa : p a = 0 := by
      by_contra h
      exact ha (by simpa [mem_support_iff, Set.Finite.mem_toFinset] using h)
    rw [hpa]
    simp only [ENNReal.toReal_zero, zero_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg (hg i))

end PMF
