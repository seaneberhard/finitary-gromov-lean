import Vtlean.PinskerBound
import Vtlean.JointEntropy
import Vtlean.PMFLemmas

/-!
# BDCKY's Lemma 17: a chi-squared/Kullback-Leibler Cauchy-Schwarz bound

For two finitely-supported probability weight functions `p, q : Ω → ℝ` on a finite set `S`
and a vector-valued `f : Ω → E`,
`‖∑ x ∈ S, p x • f x - ∑ x ∈ S, q x • f x‖ ^ 2
  ≤ 2 * (∑ x ∈ S, p x * log (p x / q x)) * (∑ x ∈ S, p x * ‖f x‖ ^ 2 + ∑ x ∈ S, q x * ‖f x‖ ^ 2)`.

This is BDCKY's Lemma 17 (Appendix A of *Minimal growth harmonic functions on lamplighter
groups*), generalized from real-valued `f` to vector-valued `f` (the proof is identical,
replacing the pointwise equality `|∑ (p - q) f| = ∑ |p - q| |f|` by the triangle inequality).
-/

namespace Vtlean

/-- The pointwise chi-squared/KL bound, `p, q ≥ 0` form: `(p - q) ^ 2 / (p + q) ≤
2 * (p * log (p / q) - p + q)`. (BDCKY's `dBTV` summand bounded by twice the KL summand.) -/
private lemma sq_sub_div_add_le_two_mul_log {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (habs : q = 0 → p = 0) :
    (p - q) ^ 2 / (p + q) ≤ 2 * (p * Real.log (p / q) - p + q) := by
  rcases hq.lt_or_eq with hqpos | hq0
  swap
  · rw [habs hq0.symm, ← hq0]; norm_num
  rcases hp.lt_or_eq with hppos | hp0
  swap
  · rw [← hp0]
    have hq2 : q ^ 2 / q = q := by
      rw [sq]; exact mul_div_cancel_left₀ q (ne_of_gt hqpos)
    rw [zero_add, show ((0:ℝ) - q) ^ 2 = q ^ 2 by ring, hq2, zero_mul]
    linarith [hqpos]
  · have hξpos : (0 : ℝ) < p / q := div_pos hppos hqpos
    have hkey := sq_div_two_mul_add_one_le_mul_log_sub_add_one hξpos
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + p / q))] at hkey
    rw [div_le_iff₀ (show (0 : ℝ) < p + q by linarith)]
    have hqne : q ≠ 0 := ne_of_gt hqpos
    field_simp at hkey
    nlinarith [hkey, sq_nonneg (p - q), hppos.le, hqpos.le, mul_pos hppos hqpos]

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **BDCKY's Lemma 17** (vector-valued form). For finitely-supported probability weight
functions `p, q : Ω → ℝ` on a finite set `S` (`p, q ≥ 0` on `S`, summing to `1`, `p`
absolutely continuous with respect to `q`) and `f : Ω → E`,
`‖∑ x ∈ S, p x • f x - ∑ x ∈ S, q x • f x‖ ^ 2 ≤ 2 * (∑ x ∈ S, p x * log (p x / q x)) *
  (∑ x ∈ S, p x * ‖f x‖ ^ 2 + ∑ x ∈ S, q x * ‖f x‖ ^ 2)`. -/
theorem chiSq_cauchySchwarz_bound (S : Finset Ω) (p q : Ω → ℝ) (f : Ω → E)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x) (habs : ∀ x ∈ S, q x = 0 → p x = 0)
    (hpsum : ∑ x ∈ S, p x = 1) (hqsum : ∑ x ∈ S, q x = 1) :
    ‖∑ x ∈ S, p x • f x - ∑ x ∈ S, q x • f x‖ ^ 2
      ≤ 2 * (∑ x ∈ S, p x * Real.log (p x / q x)) *
          (∑ x ∈ S, p x * ‖f x‖ ^ 2 + ∑ x ∈ S, q x * ‖f x‖ ^ 2) := by
  have hdiff : ∑ x ∈ S, p x • f x - ∑ x ∈ S, q x • f x = ∑ x ∈ S, (p x - q x) • f x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => (sub_smul (p x) (q x) (f x)).symm)
  rw [hdiff]
  set r : Ω → ℝ := fun x => |p x - q x| * ‖f x‖ with hr_def
  have htri : ‖∑ x ∈ S, (p x - q x) • f x‖ ≤ ∑ x ∈ S, r x := by
    calc ‖∑ x ∈ S, (p x - q x) • f x‖ ≤ ∑ x ∈ S, ‖(p x - q x) • f x‖ := norm_sum_le _ _
      _ = ∑ x ∈ S, r x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
  set A : Ω → ℝ := fun x => (p x - q x) ^ 2 / (p x + q x) with hA_def
  set B : Ω → ℝ := fun x => (p x + q x) * ‖f x‖ ^ 2 with hB_def
  have hrsq : ∀ x ∈ S, r x ^ 2 ≤ A x * B x := by
    intro x hx
    rcases eq_or_ne (p x + q x) 0 with h0 | hne
    · have hpx0 : p x = 0 := by linarith [hp x hx, hq x hx, h0]
      have hqx0 : q x = 0 := by linarith [hp x hx, hq x hx, h0]
      simp [hr_def, hA_def, hB_def, hpx0, hqx0]
    · have : A x * B x = (p x - q x) ^ 2 * ‖f x‖ ^ 2 := by
        rw [hA_def, hB_def]; field_simp
      rw [this, hr_def]
      rw [mul_pow, sq_abs]
  have hCS : (∑ x ∈ S, r x) ^ 2 ≤ (∑ x ∈ S, A x) * ∑ x ∈ S, B x :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun x hx => div_nonneg (sq_nonneg _) (by linarith [hp x hx, hq x hx]))
      (fun x hx => mul_nonneg (by linarith [hp x hx, hq x hx]) (sq_nonneg _)) hrsq
  have hAbound : ∑ x ∈ S, A x ≤ 2 * ∑ x ∈ S, p x * Real.log (p x / q x) := by
    have hpt : ∀ x ∈ S, A x ≤ 2 * (p x * Real.log (p x / q x) - p x + q x) := by
      intro x hx
      exact sq_sub_div_add_le_two_mul_log (hp x hx) (hq x hx) (habs x hx)
    calc ∑ x ∈ S, A x ≤ ∑ x ∈ S, 2 * (p x * Real.log (p x / q x) - p x + q x) :=
          Finset.sum_le_sum hpt
      _ = 2 * ∑ x ∈ S, p x * Real.log (p x / q x) - 2 * ∑ x ∈ S, p x + 2 * ∑ x ∈ S, q x := by
          rw [Finset.sum_congr rfl (fun x (_ : x ∈ S) =>
              show 2 * (p x * Real.log (p x / q x) - p x + q x)
                = 2 * (p x * Real.log (p x / q x)) - 2 * p x + 2 * q x by ring),
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
      _ = 2 * ∑ x ∈ S, p x * Real.log (p x / q x) := by rw [hpsum, hqsum]; ring
  have hBeq : ∑ x ∈ S, B x = ∑ x ∈ S, p x * ‖f x‖ ^ 2 + ∑ x ∈ S, q x * ‖f x‖ ^ 2 := by
    rw [hB_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hBnonneg : 0 ≤ ∑ x ∈ S, B x :=
    Finset.sum_nonneg (fun x hx => mul_nonneg (by linarith [hp x hx, hq x hx]) (sq_nonneg _))
  calc ‖∑ x ∈ S, (p x - q x) • f x‖ ^ 2 ≤ (∑ x ∈ S, r x) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ x ∈ S, A x) * ∑ x ∈ S, B x := hCS
    _ ≤ (2 * ∑ x ∈ S, p x * Real.log (p x / q x)) * ∑ x ∈ S, B x :=
        mul_le_mul_of_nonneg_right hAbound hBnonneg
    _ = 2 * (∑ x ∈ S, p x * Real.log (p x / q x)) *
          (∑ x ∈ S, p x * ‖f x‖ ^ 2 + ∑ x ∈ S, q x * ‖f x‖ ^ 2) := by rw [hBeq]

/-- The pointwise Gibbs bound: `x - y ≤ x * log (x / y)` for `x, y ≥ 0` (`y = 0 → x = 0`). -/
private lemma mul_log_div_ge_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (habs : y = 0 → x = 0) :
    x - y ≤ x * Real.log (x / y) := by
  rcases hy.lt_or_eq with hypos | hy0
  swap
  · rw [habs hy0.symm, ← hy0]; norm_num
  rcases hx.lt_or_eq with hxpos | hx0
  swap
  · rw [← hx0]; simp; linarith
  have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
  rw [Real.log_div (ne_of_gt hypos) (ne_of_gt hxpos)] at h1
  have h2 : 1 - y / x ≤ Real.log (x / y) := by
    rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hypos)]
    linarith
  have h3 : x * (1 - y / x) ≤ x * Real.log (x / y) := mul_le_mul_of_nonneg_left h2 hxpos.le
  have heq : x * (1 - y / x) = x - y := by field_simp
  linarith [h3, heq]

/-- **Gibbs' inequality** (finite-sum form): for `p, q : Ω → ℝ` nonnegative on `S`, summing to
`1`, with `p` absolutely continuous w.r.t. `q`, the Kullback–Leibler sum is nonnegative. -/
theorem sum_mul_log_div_nonneg {Ω : Type*} (S : Finset Ω) (p q : Ω → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x) (habs : ∀ x ∈ S, q x = 0 → p x = 0)
    (hpsum : ∑ x ∈ S, p x = 1) (hqsum : ∑ x ∈ S, q x = 1) :
    0 ≤ ∑ x ∈ S, p x * Real.log (p x / q x) := by
  have hpt : ∀ x ∈ S, p x - q x ≤ p x * Real.log (p x / q x) :=
    fun x hx => mul_log_div_ge_sub (hp x hx) (hq x hx) (habs x hx)
  have hsum : ∑ x ∈ S, (p x - q x) ≤ ∑ x ∈ S, p x * Real.log (p x / q x) :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, hpsum, hqsum] at hsum
  linarith

end Vtlean

open scoped ProbabilityTheory MeasureTheory

namespace PMF

variable {W U E : Type*} [MeasurableSpace W] [DiscreteMeasurableSpace W]
  [MeasurableSpace U] [DiscreteMeasurableSpace U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **BDCKY's Corollary 18** (`bindMap` version). Let `φ : PMF W` have finite support and
`ψ : W → PMF U` have a uniform finite support bound. For `f : U → E`,
`E_w [ ‖E[f | ψ w] − E[f | φ.bind ψ]‖ ] ≤ 2 √I(X,Y) √(E[‖f‖²])`, where `X` is the second
coordinate and `Y` the first coordinate of the pairing of `φ` with `ψ`'s output (so `X`'s law
is `φ.bind ψ`, and `X`'s law conditioned on `Y = w` is `ψ w`). -/
theorem corollary18_bound (φ : PMF W) (ψ : W → PMF U) (hWfin : φ.support.Finite)
    (hUfin : (⋃ w ∈ φ.support, (ψ w).support).Finite) (f : U → E) :
    (∫ w, ‖(∫ u, f u ∂(ψ w).toMeasure) - (∫ u, f u ∂(φ.bind ψ).toMeasure)‖ ∂φ.toMeasure)
      ≤ 2 * Real.sqrt (ProbabilityTheory.measureMutualInfo
              (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure)
          * Real.sqrt (∫ u, ‖f u‖ ^ 2 ∂(φ.bind ψ).toMeasure) := by
  classical
  set W' : Finset W := hWfin.toFinset with hW'_def
  set U' : Finset U := hUfin.toFinset with hU'_def
  have hW'_support : ∀ w, w ∈ W' ↔ w ∈ φ.support := fun w => by
    rw [hW'_def, Set.Finite.mem_toFinset]
  have hUsup : ∀ w ∈ W', (ψ w).support ⊆ (U' : Set U) := by
    intro w hw
    rw [hU'_def, Set.Finite.coe_toFinset]
    intro u hu
    rw [Set.mem_iUnion₂]
    exact ⟨w, (hW'_support w).mp hw, hu⟩
  have hmixUsup : (φ.bind ψ).support ⊆ (U' : Set U) := by
    rw [PMF.support_bind]
    intro u hu
    rw [Set.mem_iUnion₂] at hu
    obtain ⟨w, hw, hu⟩ := hu
    exact hUsup w ((hW'_support w).mpr hw) hu
  set p : W → ℝ := fun w => (φ w).toReal with hp_def
  set q : U → ℝ := fun u => ((φ.bind ψ) u).toReal with hq_def
  have hpnonneg : ∀ w, 0 ≤ p w := fun _ => ENNReal.toReal_nonneg
  have hqnonneg : ∀ u, 0 ≤ q u := fun _ => ENNReal.toReal_nonneg
  have hqval : ∀ u ∈ U', q u = ∑ w ∈ W', p w * ((ψ w) u).toReal := by
    intro u _
    show ((φ.bind ψ) u).toReal = _
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun w => ne_of_lt
      (lt_of_le_of_lt (mul_le_mul' (PMF.coe_le_one φ w) (PMF.coe_le_one (ψ w) u)) (by simp)))]
    simp_rw [ENNReal.toReal_mul]
    apply tsum_eq_sum
    intro w hw
    have : φ w = 0 := by
      by_contra h
      exact hw ((hW'_support w).mpr ((PMF.mem_support_iff _ _).mpr h))
    simp [this, hp_def]
  have hWcompl : φ.toMeasure (↑W' : Set W)ᶜ = 0 := by
    rw [φ.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
      Set.disjoint_compl_right_iff_subset, hW'_def, Set.Finite.coe_toFinset]
  have hWsum1 : ∑ w ∈ W', p w = 1 := by
    have hrealcompl : φ.toMeasure.real (↑W' : Set W)ᶜ = 0 := by
      rw [MeasureTheory.Measure.real, hWcompl]; simp
    have hrealW : φ.toMeasure.real (↑W' : Set W) = 1 := by
      have heq := MeasureTheory.probReal_compl_eq_one_sub
        (μ := φ.toMeasure) (s := (↑W' : Set W)) MeasurableSet.of_discrete
      rw [hrealcompl] at heq
      linarith
    rw [← MeasureTheory.sum_measureReal_singleton W'] at hrealW
    rw [← hrealW]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, hp_def]
  have hUsumw : ∀ w ∈ W', ∑ u ∈ U', ((ψ w) u).toReal = 1 := by
    intro w hw
    have hUcompl : (ψ w).toMeasure (↑U' : Set U)ᶜ = 0 := by
      rw [(ψ w).toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
        Set.disjoint_compl_right_iff_subset]
      exact hUsup w hw
    have hrealcompl : (ψ w).toMeasure.real (↑U' : Set U)ᶜ = 0 := by
      rw [MeasureTheory.Measure.real, hUcompl]; simp
    have hrealU : (ψ w).toMeasure.real (↑U' : Set U) = 1 := by
      have heq := MeasureTheory.probReal_compl_eq_one_sub
        (μ := (ψ w).toMeasure) (s := (↑U' : Set U)) MeasurableSet.of_discrete
      rw [hrealcompl] at heq
      linarith
    rw [← MeasureTheory.sum_measureReal_singleton U'] at hrealU
    rw [← hrealU]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  have hqsum1 : ∑ u ∈ U', q u = 1 := by
    rw [Finset.sum_congr rfl hqval, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun w (_ : w ∈ W') => (Finset.mul_sum U' (fun u => ((ψ w) u).toReal)
      (p w)).symm)]
    rw [Finset.sum_congr rfl (fun w hw => by rw [hUsumw w hw])]
    simpa using hWsum1
  -- Integral-to-Finset.sum conversions.
  have hLHS : (∫ w, ‖(∫ u, f u ∂(ψ w).toMeasure) - (∫ u, f u ∂(φ.bind ψ).toMeasure)‖ ∂φ.toMeasure)
      = ∑ w ∈ W', p w *
          ‖(∑ u ∈ U', ((ψ w) u).toReal • f u) - (∑ u ∈ U', q u • f u)‖ := by
    rw [PMF.integral_eq_sum_of_support_subset (s := W')
      (by rw [hW'_def]; simp)
      (fun w => ‖(∫ u, f u ∂(ψ w).toMeasure) - (∫ u, f u ∂(φ.bind ψ).toMeasure)‖)]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [smul_eq_mul, PMF.integral_eq_sum_of_support_subset (hUsup w hw) f,
      PMF.integral_eq_sum_of_support_subset hmixUsup f]
  have hEint : (∫ u, ‖f u‖ ^ 2 ∂(φ.bind ψ).toMeasure) = ∑ u ∈ U', q u * ‖f u‖ ^ 2 := by
    rw [PMF.integral_eq_sum_of_support_subset hmixUsup (fun u => ‖f u‖ ^ 2)]
    exact Finset.sum_congr rfl (fun u _ => by rw [smul_eq_mul])
  rw [hLHS, hEint]
  set Dw : W → ℝ := fun w => ∑ u ∈ U', ((ψ w) u).toReal * Real.log (((ψ w) u).toReal / q u)
    with hDw_def
  set Ew : W → ℝ := fun w => ∑ u ∈ U', ((ψ w) u).toReal * ‖f u‖ ^ 2 with hEw_def
  set Etot : ℝ := ∑ u ∈ U', q u * ‖f u‖ ^ 2 with hEtot_def
  have hEwnonneg : ∀ w, 0 ≤ Ew w :=
    fun _ => Finset.sum_nonneg (fun u _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hEtotnonneg : 0 ≤ Etot :=
    Finset.sum_nonneg (fun u _ => mul_nonneg (hqnonneg u) (sq_nonneg _))
  have hkey : ∀ w ∈ W',
      (p w * ‖(∑ u ∈ U', ((ψ w) u).toReal • f u) - (∑ u ∈ U', q u • f u)‖) ^ 2
        ≤ (p w * (2 * Dw w)) * (p w * (Ew w + Etot)) := by
    intro w hw
    rcases eq_or_lt_of_le (hpnonneg w) with hpw0 | hpwpos
    · rw [← hpw0]; norm_num
    have habs : ∀ u ∈ U', q u = 0 → ((ψ w) u).toReal = 0 := by
      intro u hu hqu0
      have hle : p w * ((ψ w) u).toReal ≤ q u := by
        rw [hqval u hu]
        exact Finset.single_le_sum
          (f := fun w' => p w' * ((ψ w') u).toReal)
          (fun w' _ => mul_nonneg (hpnonneg w') ENNReal.toReal_nonneg) hw
      rw [hqu0] at hle
      nlinarith [hle, mul_nonneg (hpnonneg w) (ENNReal.toReal_nonneg (a := (ψ w) u)), hpwpos]
    have hCS := Vtlean.chiSq_cauchySchwarz_bound U' (fun u => ((ψ w) u).toReal) q f
      (fun u _ => ENNReal.toReal_nonneg) (fun u _ => hqnonneg u) habs (hUsumw w hw) hqsum1
    calc (p w * ‖(∑ u ∈ U', ((ψ w) u).toReal • f u) - (∑ u ∈ U', q u • f u)‖) ^ 2
        = p w ^ 2 * ‖(∑ u ∈ U', ((ψ w) u).toReal • f u) - (∑ u ∈ U', q u • f u)‖ ^ 2 := by ring
      _ ≤ p w ^ 2 * (2 * Dw w * (Ew w + Etot)) := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = (p w * (2 * Dw w)) * (p w * (Ew w + Etot)) := by ring
  have hfnonneg : ∀ w ∈ W', 0 ≤ p w * (2 * Dw w) := by
    intro w hw
    rcases eq_or_lt_of_le (hpnonneg w) with hpw0 | hpwpos
    · rw [← hpw0]; norm_num
    have habs : ∀ u ∈ U', q u = 0 → ((ψ w) u).toReal = 0 := by
      intro u hu hqu0
      have hle : p w * ((ψ w) u).toReal ≤ q u := by
        rw [hqval u hu]
        exact Finset.single_le_sum
          (f := fun w' => p w' * ((ψ w') u).toReal)
          (fun w' _ => mul_nonneg (hpnonneg w') ENNReal.toReal_nonneg) hw
      rw [hqu0] at hle
      nlinarith [hle, mul_nonneg (hpnonneg w) (ENNReal.toReal_nonneg (a := (ψ w) u)), hpwpos]
    have hDwnn := Vtlean.sum_mul_log_div_nonneg U' _ q (fun u _ => ENNReal.toReal_nonneg)
      (fun u _ => hqnonneg u) habs (hUsumw w hw) hqsum1
    exact mul_nonneg hpwpos.le (by linarith [hDwnn])
  have hCSouter : (∑ w ∈ W', p w *
      ‖(∑ u ∈ U', ((ψ w) u).toReal • f u) - (∑ u ∈ U', q u • f u)‖) ^ 2
      ≤ (∑ w ∈ W', p w * (2 * Dw w)) * ∑ w ∈ W', p w * (Ew w + Etot) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul W'
      hfnonneg
      (fun w _ => mul_nonneg (hpnonneg w) (by linarith [hEwnonneg w, hEtotnonneg]))
      hkey
  have hmutinfo : ∑ w ∈ W', p w * (2 * Dw w)
      = 2 * ProbabilityTheory.measureMutualInfo
          (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure := by
    rw [PMF.measureMutualInfo_bindMap_eq φ ψ hWfin hUfin]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => by simp only [hDw_def]; ring)
  have hEsum : ∑ w ∈ W', p w * (Ew w + Etot) = 2 * Etot := by
    have hsplit : ∑ w ∈ W', p w * (Ew w + Etot)
        = ∑ w ∈ W', p w * Ew w + ∑ w ∈ W', p w * Etot := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun w _ => by ring)
    rw [hsplit, ← Finset.sum_mul, hWsum1, one_mul]
    have hEwsum : ∑ w ∈ W', p w * Ew w = Etot := by
      rw [hEw_def, hEtot_def]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [hqval u hu, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun w _ => by ring)
    rw [hEwsum]
    ring
  rw [hmutinfo, hEsum] at hCSouter
  have hjointfin : (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).support.Finite := by
    rw [PMF.support_bind]
    refine Set.Finite.biUnion hWfin (fun w hw => ?_)
    rw [PMF.support_map]
    exact Set.Finite.image _ (Set.Finite.subset hUfin
      (Set.subset_biUnion_of_mem (u := fun w => (ψ w).support) hw))
  have := PMF.finiteSupport_toMeasure _ hjointfin
  have hIm_nonneg : 0 ≤ ProbabilityTheory.measureMutualInfo
      (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure :=
    ProbabilityTheory.measureMutualInfo_nonneg
  have hLHSnonneg : 0 ≤ ∑ w ∈ W', p w *
      ‖(∑ u ∈ U', ((ψ w) u).toReal • f u) - (∑ u ∈ U', q u • f u)‖ :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (hpnonneg w) (norm_nonneg _))
  have hbound_sq : (∑ w ∈ W', p w *
      ‖(∑ u ∈ U', ((ψ w) u).toReal • f u) - (∑ u ∈ U', q u • f u)‖) ^ 2
      ≤ (2 * Real.sqrt (ProbabilityTheory.measureMutualInfo
              (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure) *
          Real.sqrt Etot) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hIm_nonneg, Real.sq_sqrt hEtotnonneg]
    calc (∑ w ∈ W', p w *
        ‖(∑ u ∈ U', ((ψ w) u).toReal • f u) - (∑ u ∈ U', q u • f u)‖) ^ 2
        ≤ (2 * ProbabilityTheory.measureMutualInfo
            (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure) * (2 * Etot) := hCSouter
      _ = 2 ^ 2 * ProbabilityTheory.measureMutualInfo
            (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure * Etot := by ring
  have hRHSnonneg : 0 ≤ 2 * Real.sqrt (ProbabilityTheory.measureMutualInfo
      (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure) * Real.sqrt Etot := by positivity
  have hfinal := Real.sqrt_le_sqrt hbound_sq
  rwa [Real.sqrt_sq hLHSnonneg, Real.sqrt_sq hRHSnonneg] at hfinal

end PMF
