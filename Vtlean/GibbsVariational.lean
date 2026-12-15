import Vtlean.CorollaryEighteen
import Vtlean.JointEntropy

/-!
# A finite Gibbs variational inequality

This file proves the finite form of the Gibbs variational inequality used in the sharp
dimension argument. It is phrased in terms of the finite sums already used by
`Vtlean.CorollaryEighteen`, so no conversion to Mathlib's measure-theoretic KL divergence is
needed.

The final two results specialize the inequality to the conditional random-walk laws
`walkPMF n w` and their mixture `walkPMF (n + 1) v`. Averaging the conditional KL sums is
exactly `incrementalEntropy n v`, by `PMF.measureMutualInfo_bindMap_eq` and
`measureMutualInfo_jointPMF_eq`.
-/

open scoped ENNReal ProbabilityTheory MeasureTheory

namespace Vtlean

/-- **Finite Gibbs variational inequality.** If `p` is absolutely continuous with respect
to `q`, then

`sum p * psi - log (sum q * exp psi) <= sum p * log (p / q)`.

The proof applies `sum_mul_log_div_nonneg` to the exponentially tilted probability weights
`q(x) exp(psi(x)) / Z`. -/
theorem sum_mul_sub_log_sum_mul_exp_le_sum_mul_log_div {Ω : Type*}
    (S : Finset Ω) (p q ψ : Ω → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (habs : ∀ x ∈ S, q x = 0 → p x = 0)
    (hpsum : (∑ x ∈ S, p x) = 1) (hqsum : (∑ x ∈ S, q x) = 1) :
    (∑ x ∈ S, p x * ψ x) - Real.log (∑ x ∈ S, q x * Real.exp (ψ x)) ≤
      ∑ x ∈ S, p x * Real.log (p x / q x) := by
  classical
  let Z : ℝ := ∑ x ∈ S, q x * Real.exp (ψ x)
  have hq_exists : ∃ x, x ∈ S ∧ 0 < q x := by
    rw [← Finset.sum_pos_iff_of_nonneg hq, hqsum]
    norm_num
  have hZpos : 0 < Z := by
    apply Finset.sum_pos'
    · intro x hx
      exact mul_nonneg (hq x hx) (Real.exp_pos _).le
    · obtain ⟨x, hx, hqx⟩ := hq_exists
      exact ⟨x, hx, mul_pos hqx (Real.exp_pos _)⟩
  let qψ : Ω → ℝ := fun x => q x * Real.exp (ψ x) / Z
  have hqψ_nonneg : ∀ x ∈ S, 0 ≤ qψ x := by
    intro x hx
    exact div_nonneg (mul_nonneg (hq x hx) (Real.exp_pos _).le) hZpos.le
  have hqψ_sum : (∑ x ∈ S, qψ x) = 1 := by
    simp only [qψ]
    rw [← Finset.sum_div]
    exact div_self hZpos.ne'
  have habs_qψ : ∀ x ∈ S, qψ x = 0 → p x = 0 := by
    intro x hx hzero
    apply habs x hx
    simpa [qψ, hZpos.ne', Real.exp_ne_zero] using hzero
  have hKL := sum_mul_log_div_nonneg S p qψ hp hqψ_nonneg habs_qψ hpsum hqψ_sum
  have hterm : ∀ x ∈ S,
      p x * Real.log (p x / qψ x) =
        p x * Real.log (p x / q x) - p x * ψ x + p x * Real.log Z := by
    intro x hx
    by_cases hpx : p x = 0
    · simp [hpx]
    have hqne : q x ≠ 0 := fun hzero => hpx (habs x hx hzero)
    have hratio : p x / qψ x = (p x / q x) * Z / Real.exp (ψ x) := by
      simp only [qψ]
      field_simp [hpx, hqne, hZpos.ne', Real.exp_ne_zero]
    rw [hratio,
      Real.log_div (mul_ne_zero (div_ne_zero hpx hqne) hZpos.ne') (Real.exp_ne_zero _),
      Real.log_mul (div_ne_zero hpx hqne) hZpos.ne', Real.log_div hpx hqne,
      Real.log_exp]
    ring
  have hrewrite :
      (∑ x ∈ S, p x * Real.log (p x / qψ x)) =
        (∑ x ∈ S, p x * Real.log (p x / q x)) -
          (∑ x ∈ S, p x * ψ x) + Real.log Z := by
    calc
      (∑ x ∈ S, p x * Real.log (p x / qψ x)) =
          ∑ x ∈ S,
            (p x * Real.log (p x / q x) - p x * ψ x + p x * Real.log Z) :=
        Finset.sum_congr rfl hterm
      _ = (∑ x ∈ S, p x * Real.log (p x / q x)) -
            (∑ x ∈ S, p x * ψ x) + (∑ x ∈ S, p x) * Real.log Z := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (∑ x ∈ S, p x * Real.log (p x / q x)) -
            (∑ x ∈ S, p x * ψ x) + Real.log Z := by rw [hpsum, one_mul]
  rw [hrewrite] at hKL
  change (∑ x ∈ S, p x * ψ x) - Real.log Z ≤
    ∑ x ∈ S, p x * Real.log (p x / q x)
  linarith

end Vtlean

namespace PMF

variable {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- The real masses of a PMF sum to one over any finite set containing its support. -/
theorem sum_toReal_eq_one_of_support_subset (p : PMF Ω) (S : Finset Ω)
    (hS : p.support ⊆ (S : Set Ω)) : (∑ x ∈ S, (p x).toReal) = 1 := by
  have hcompl : p.toMeasure ((S : Set Ω)ᶜ) = 0 := by
    rw [p.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
      Set.disjoint_compl_right_iff_subset]
    exact hS
  have hrealcompl : p.toMeasure.real ((S : Set Ω)ᶜ) = 0 := by
    rw [MeasureTheory.Measure.real, hcompl]
    simp
  have hrealS : p.toMeasure.real (S : Set Ω) = 1 := by
    have heq := MeasureTheory.probReal_compl_eq_one_sub
      (μ := p.toMeasure) (s := (S : Set Ω)) MeasurableSet.of_discrete
    rw [hrealcompl] at heq
    linarith
  rw [← MeasureTheory.sum_measureReal_singleton S] at hrealS
  rw [← hrealS]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [MeasureTheory.Measure.real,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x)]

/-- PMF/integral form of the finite Gibbs variational inequality. `S` may be any common
finite support bound. Absolute continuity is stated using PMF masses to make the theorem
convenient for mixtures. -/
theorem gibbs_variational_le (S : Finset Ω) (ν μ : PMF Ω)
    (hνS : ν.support ⊆ (S : Set Ω)) (hμS : μ.support ⊆ (S : Set Ω))
    (habs : ∀ x ∈ S, μ x = 0 → ν x = 0) (ψ : Ω → ℝ) :
    (∫ x, ψ x ∂ν.toMeasure) -
        Real.log (∫ x, Real.exp (ψ x) ∂μ.toMeasure) ≤
      ∑ x ∈ S, (ν x).toReal * Real.log ((ν x).toReal / (μ x).toReal) := by
  have habs_real : ∀ x ∈ S, (μ x).toReal = 0 → (ν x).toReal = 0 := by
    intro x hx hμ0
    have hμ_ne_top : μ x ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one μ x) ENNReal.one_lt_top)
    have hμ_mass_zero : μ x = 0 :=
      (ENNReal.toReal_eq_zero_iff (μ x)).mp hμ0 |>.resolve_right hμ_ne_top
    rw [habs x hx hμ_mass_zero]
    exact ENNReal.toReal_zero
  have hcore := Vtlean.sum_mul_sub_log_sum_mul_exp_le_sum_mul_log_div S
    (fun x => (ν x).toReal) (fun x => (μ x).toReal) ψ
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg) habs_real
    (PMF.sum_toReal_eq_one_of_support_subset ν S hνS)
    (PMF.sum_toReal_eq_one_of_support_subset μ S hμS)
  rw [PMF.integral_eq_sum_of_support_subset hνS ψ,
    PMF.integral_eq_sum_of_support_subset hμS (fun x => Real.exp (ψ x))]
  simpa only [smul_eq_mul] using hcore

end PMF

namespace Vtlean.VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (Γ : Vtlean.VTGraph V)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The real mass of `stepPMF v` at `w` is the transition weight `ν(v,w)`. -/
@[simp] lemma stepPMF_apply_toReal (v w : V) : ((Γ.stepPMF v) w).toReal = Γ.ν v w := by
  have hν : (Γ.stepPMF v) w = ENNReal.ofReal (Γ.ν v w) := rfl
  rw [hν, ENNReal.toReal_ofReal (Γ.ν_nonneg v w)]

/-- Gibbs' inequality averaged over the first step of the walk. The right-hand side is the
incremental entropy because it is the mutual information between `X_1` and `X_(n+1)`. -/
theorem gibbs_walk_integral_le (n : ℕ) (v : V) (Ψ : V → V → ℝ) :
    (∫ w,
        ((∫ x, Ψ w x ∂(Γ.walkPMF n w).toMeasure) -
          Real.log (∫ x, Real.exp (Ψ w x) ∂(Γ.walkPMF (n + 1) v).toMeasure))
      ∂(Γ.stepPMF v).toMeasure) ≤ Γ.incrementalEntropy n v := by
  classical
  let hW := Γ.support_stepPMF_finite v
  let hU := Γ.union_support_walkPMF_finite n v
  have hmixS : (Γ.walkPMF (n + 1) v).support ⊆ (hU.toFinset : Set V) := by
    rw [Γ.walkPMF_succ' v n, PMF.support_bind, Set.Finite.coe_toFinset]
  have hcond_mix : ∀ w ∈ hW.toFinset,
      (Γ.walkPMF n w).support ⊆ (Γ.walkPMF (n + 1) v).support := by
    intro w hw
    rw [Γ.walkPMF_succ' v n, PMF.support_bind]
    exact Set.subset_biUnion_of_mem (u := fun a => (Γ.walkPMF n a).support)
      (hW.mem_toFinset.mp hw)
  have hgibbs : ∀ w ∈ hW.toFinset,
      (∫ x, Ψ w x ∂(Γ.walkPMF n w).toMeasure) -
          Real.log (∫ x, Real.exp (Ψ w x) ∂(Γ.walkPMF (n + 1) v).toMeasure) ≤
        ∑ x ∈ hU.toFinset, ((Γ.walkPMF n w) x).toReal *
          Real.log (((Γ.walkPMF n w) x).toReal /
            ((Γ.walkPMF (n + 1) v) x).toReal) := by
    intro w hw
    have hcondS := (hcond_mix w hw).trans hmixS
    have habs : ∀ x ∈ hU.toFinset,
        Γ.walkPMF (n + 1) v x = 0 → Γ.walkPMF n w x = 0 := by
      intro x _ hmix_zero
      by_contra hcond_zero
      have hxcond : x ∈ (Γ.walkPMF n w).support :=
        (PMF.mem_support_iff _ _).mpr hcond_zero
      have hxmix := hcond_mix w hw hxcond
      exact ((PMF.mem_support_iff _ _).mp hxmix) hmix_zero
    exact PMF.gibbs_variational_le hU.toFinset (Γ.walkPMF n w)
      (Γ.walkPMF (n + 1) v) hcondS hmixS habs (Ψ w)
  have hsum :
      ∑ w ∈ hW.toFinset, ((Γ.stepPMF v) w).toReal *
          ((∫ x, Ψ w x ∂(Γ.walkPMF n w).toMeasure) -
            Real.log (∫ x, Real.exp (Ψ w x) ∂(Γ.walkPMF (n + 1) v).toMeasure)) ≤
        ∑ w ∈ hW.toFinset, ((Γ.stepPMF v) w).toReal *
          (∑ x ∈ hU.toFinset, ((Γ.walkPMF n w) x).toReal *
            Real.log (((Γ.walkPMF n w) x).toReal /
              ((Γ.walkPMF (n + 1) v) x).toReal)) := by
    exact Finset.sum_le_sum (fun w hw =>
      mul_le_mul_of_nonneg_left (hgibbs w hw) ENNReal.toReal_nonneg)
  have hmi := PMF.measureMutualInfo_bindMap_eq (Γ.stepPMF v) (Γ.walkPMF n) hW hU
  have hbind : (Γ.stepPMF v).bind (Γ.walkPMF n) = Γ.walkPMF (n + 1) v :=
    (Γ.walkPMF_succ' v n).symm
  rw [hbind] at hmi
  have hrhs :
      (∑ w ∈ hW.toFinset, ((Γ.stepPMF v) w).toReal *
          (∑ x ∈ hU.toFinset, ((Γ.walkPMF n w) x).toReal *
            Real.log (((Γ.walkPMF n w) x).toReal /
              ((Γ.walkPMF (n + 1) v) x).toReal))) = Γ.incrementalEntropy n v :=
    hmi.symm.trans (Γ.measureMutualInfo_jointPMF_eq n v)
  rw [PMF.integral_eq_sum_of_support_subset (s := hW.toFinset) (by simp)]
  simpa only [smul_eq_mul] using hsum.trans_eq hrhs

/-- Finite neighbour-sum form of `gibbs_walk_integral_le`, matching the form used in the
sharp dimension proof. -/
theorem weighted_gibbs_walk_le (n : ℕ) (v : V) (Ψ : V → V → ℝ) :
    ∑ w ∈ Γ.neighborFinset v, Γ.ν v w *
        ((∫ x, Ψ w x ∂(Γ.walkPMF n w).toMeasure) -
          Real.log (∫ x, Real.exp (Ψ w x) ∂(Γ.walkPMF (n + 1) v).toMeasure)) ≤
      Γ.incrementalEntropy n v := by
  have h := Γ.gibbs_walk_integral_le n v Ψ
  have hsupport : (Γ.stepPMF v).support ⊆ (Γ.neighborFinset v : Set V) := by
    show (Γ.stepPMF v).support ⊆ (Γ.neighborFinset v : Set V)
    rw [stepPMF, PMF.support_ofFinset]
    exact Set.inter_subset_left
  rw [PMF.integral_eq_sum_of_support_subset hsupport] at h
  simpa only [smul_eq_mul, Γ.stepPMF_apply_toReal] using h

end Vtlean.VTGraph
