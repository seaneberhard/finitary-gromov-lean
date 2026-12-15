import Vtlean.GrowthEntropy
import PFR.ForMathlib.Entropy.Measure
import PFR.ForMathlib.Entropy.Basic

/-!
# The joint entropy of `(X_1^v, X_{n+1}^v)`, and `h(n) ≥ 0`

This file computes the entropy of the joint law `jointPMF n v` of `(X_1^v, X_{n+1}^v)` directly
(via the explicit product structure of the `PMF.bind`/`PMF.map` construction and the identity
`negMulLog (x*y) = y * negMulLog x + x * negMulLog y`), obtaining
`Hm[jointPMF n v] = H_1 + H_n`. Combined with PFR's `measureMutualInfo_nonneg`
(applied via `measureMutualInfo`'s direct formula `Im[μ] = H[fst] + H[snd] - H[μ]`), this proves
`Vtlean.VTGraph.incrementalEntropy_nonneg` — Eberhard–Manners, equation `(2.2)` and the
subadditivity remark right after it — without needing the general conditional-entropy /
`Measure.cond` machinery.
-/

open Real
open scoped ENNReal ProbabilityTheory MeasureTheory

namespace PMF

/-- A `PMF` with finite support gives a measure with `ProbabilityTheory.FiniteSupport`. -/
theorem finiteSupport_toMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hp : p.support.Finite) : ProbabilityTheory.FiniteSupport p.toMeasure := by
  refine ⟨hp.toFinset, ?_⟩
  rw [MeasureTheory.ae_iff]
  show p.toMeasure (↑hp.toFinset : Set α)ᶜ = 0
  rw [p.toMeasure_apply_eq_zero_iff hp.toFinset.finite_toSet.measurableSet.compl,
    Set.disjoint_left]
  intro a ha hna
  exact hna (hp.mem_toFinset.mpr ha)

variable {W U : Type*}

/-- The explicit product formula for `φ.bind (fun w => (ψ w).map (fun u => (w, u)))`: this
"pairs" `φ` with a `w`-dependent second coordinate `ψ w`. -/
theorem bindMap_apply (φ : PMF W) (ψ : W → PMF U) (w : W) (u : U) :
    (φ.bind (fun w => (ψ w).map (fun u => (w, u)))) (w, u) = φ w * (ψ w) u := by
  classical
  rw [PMF.bind_apply]
  have hinner : ((ψ w).map (fun u' => (w, u'))) (w, u) = (ψ w) u := by
    rw [PMF.map_apply]
    refine tsum_eq_single u (fun u' hu' => if_neg (fun heq => hu' ?_)) |>.trans ?_
    · exact ((Prod.mk.injEq ..).mp heq).2.symm
    · simp
  rw [tsum_eq_single w (fun w' hw' => by
    have hnotmem : (w, u) ∉ ((ψ w').map (fun u' => (w', u'))).support := by
      rw [PMF.support_map]
      rintro ⟨u'', -, heq⟩
      exact hw' ((Prod.mk.injEq ..).mp heq).1
    have hz : ((ψ w').map (fun u' => (w', u'))) (w, u) = 0 := by
      by_contra hne
      exact hnotmem ((PMF.mem_support_iff _ _).mpr hne)
    rw [hz, mul_zero]), hinner]

variable [MeasurableSpace W] [DiscreteMeasurableSpace W] [MeasurableSpace U]
  [DiscreteMeasurableSpace U]

/-- **General two-block joint entropy identity.** If `φ : PMF W` has finite support, and
`ψ : W → PMF U` has entropy *constantly* `c` across `φ`'s support (with a uniform finite
support bound), then pairing `φ` with `ψ`'s output has entropy `Hm[φ] + c`. This generalizes
`Vtlean.VTGraph.entropyAt_join_eq` (and is the tool needed to compute entropies of longer
"chains" of random-walk steps, by iterating it). -/
theorem measureEntropy_bindMap_eq (φ : PMF W) (ψ : W → PMF U) (hWfin : φ.support.Finite)
    (hUfin : (⋃ w ∈ φ.support, (ψ w).support).Finite) (c : ℝ)
    (hc : ∀ w ∈ φ.support, ProbabilityTheory.measureEntropy (ψ w).toMeasure = c) :
    ProbabilityTheory.measureEntropy
        (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure
      = ProbabilityTheory.measureEntropy φ.toMeasure + c := by
  classical
  set W' : Finset W := hWfin.toFinset with hW'_def
  set U' : Finset U := hUfin.toFinset with hU'_def
  have hW'_support : ∀ w, w ∈ W' ↔ w ∈ φ.support := fun w => by
    rw [hW'_def, Set.Finite.mem_toFinset]
  have hsub : (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).support
      ⊆ ((W' ×ˢ U' : Finset (W × U)) : Set (W × U)) := by
    rintro ⟨w, u⟩ hwu
    rw [PMF.mem_support_iff] at hwu
    rw [bindMap_apply] at hwu
    have hw0 : φ w ≠ 0 := fun h => hwu (by rw [h]; ring)
    have hu0 : (ψ w) u ≠ 0 := fun h => hwu (by rw [h]; ring)
    have hwmem : w ∈ W' := (hW'_support w).mpr ((PMF.mem_support_iff _ _).mpr hw0)
    have humem : u ∈ U' := by
      rw [hU'_def, Set.Finite.mem_toFinset, Set.mem_iUnion₂]
      exact ⟨w, (hW'_support w).mp hwmem, (PMF.mem_support_iff _ _).mpr hu0⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨hwmem, humem⟩
  have hprob : MeasureTheory.IsProbabilityMeasure
      (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  have hAcompl : (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure
      (↑(W' ×ˢ U') : Set (W × U))ᶜ = 0 := by
    rw [(φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure_apply_eq_zero_iff
      (Finset.finite_toSet (W' ×ˢ U')).measurableSet.compl, Set.disjoint_compl_right_iff_subset]
    exact hsub
  rw [ProbabilityTheory.measureEntropy_of_isProbabilityMeasure_finite hAcompl,
    Finset.sum_product]
  have hval : ∀ w ∈ W', ∀ u ∈ U',
      ((φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure).real {(w, u)}
      = (φ w).toReal * ((ψ w) u).toReal := by
    intro w _ u _
    rw [MeasureTheory.Measure.real,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton (w, u)),
      bindMap_apply, ENNReal.toReal_mul]
  have hWcompl : φ.toMeasure (↑W' : Set W)ᶜ = 0 := by
    rw [φ.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
      Set.disjoint_compl_right_iff_subset, hW'_def, Set.Finite.coe_toFinset]
  have entropyφ : ProbabilityTheory.measureEntropy φ.toMeasure
      = ∑ w ∈ W', negMulLog ((φ w).toReal) := by
    rw [ProbabilityTheory.measureEntropy_of_isProbabilityMeasure_finite hWcompl]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  have hUsup : ∀ w ∈ W', (ψ w).support ⊆ (U' : Set U) := by
    intro w hw
    rw [hU'_def, Set.Finite.coe_toFinset]
    intro u hu
    rw [Set.mem_iUnion₂]
    exact ⟨w, (hW'_support w).mp hw, hu⟩
  have entropyψ : ∀ w ∈ W', ProbabilityTheory.measureEntropy (ψ w).toMeasure
      = ∑ u ∈ U', negMulLog (((ψ w) u).toReal) := by
    intro w hw
    have hUcompl : (ψ w).toMeasure (↑U' : Set U)ᶜ = 0 := by
      rw [(ψ w).toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
        Set.disjoint_compl_right_iff_subset]
      exact hUsup w hw
    rw [ProbabilityTheory.measureEntropy_of_isProbabilityMeasure_finite hUcompl]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  have hWsum1 : ∑ w ∈ W', (φ w).toReal = 1 := by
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
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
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
  rw [Finset.sum_congr rfl (fun w hw => Finset.sum_congr rfl (fun u hu => by
    rw [hval w hw u hu]))]
  have hinner : ∀ w ∈ W', ∑ u ∈ U', negMulLog ((φ w).toReal * ((ψ w) u).toReal)
      = negMulLog ((φ w).toReal) + (φ w).toReal * c := by
    intro w hw
    simp_rw [negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hUsumw w hw, one_mul,
      ← entropyψ w hw, hc w ((hW'_support w).mp hw)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hWsum1, one_mul,
    ← entropyφ]

/-- **General mutual-information identity for the `bindMap` construction.** If `φ : PMF W` has
finite support and `ψ : W → PMF U` has a uniform finite support bound (no constant-entropy
assumption on `ψ` is needed here, unlike `measureEntropy_bindMap_eq`), the mutual information
of pairing `φ` with `ψ`'s output equals the `φ`-weighted average, over `w`, of the
Kullback–Leibler-type divergence of `ψ w` from the mixture `φ.bind ψ` (BDCKY's identity
`I(X,Y) = ∑_y P(y) D(X|y‖X)`, with `X` the second coordinate and `Y` the first). -/
theorem measureMutualInfo_bindMap_eq (φ : PMF W) (ψ : W → PMF U) (hWfin : φ.support.Finite)
    (hUfin : (⋃ w ∈ φ.support, (ψ w).support).Finite) :
    ProbabilityTheory.measureMutualInfo
        (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure
      = ∑ w ∈ hWfin.toFinset, (φ w).toReal *
          ∑ u ∈ hUfin.toFinset, ((ψ w) u).toReal *
            Real.log (((ψ w) u).toReal / ((φ.bind ψ) u).toReal) := by
  classical
  set W' : Finset W := hWfin.toFinset with hW'_def
  set U' : Finset U := hUfin.toFinset with hU'_def
  have hW'_support : ∀ w, w ∈ W' ↔ w ∈ φ.support := fun w => by
    rw [hW'_def, Set.Finite.mem_toFinset]
  have hμeq : (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).map Prod.snd = φ.bind ψ := by
    rw [PMF.map_bind]
    refine congrArg φ.bind ?_
    funext w
    rw [PMF.map_comp]
    show (ψ w).map (Prod.snd ∘ fun u => (w, u)) = ψ w
    have heq : (Prod.snd ∘ fun u : U => (w, u)) = id := rfl
    rw [heq, PMF.map_id]
  have hfsteq : (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).map Prod.fst = φ := by
    rw [PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure φ]
    refine congrArg φ.bind ?_
    funext w
    rw [PMF.map_comp]
    show (ψ w).map (Prod.fst ∘ fun u => (w, u)) = PMF.pure w
    have heq : (Prod.fst ∘ fun u : U => (w, u)) = Function.const U w := rfl
    rw [heq, PMF.map_const]
  have hfstMeasure : MeasureTheory.Measure.map Prod.fst
      (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure = φ.toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_fst, hfsteq]
  have hsndMeasure : MeasureTheory.Measure.map Prod.snd
      (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure = (φ.bind ψ).toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_snd, hμeq]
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
  have hWcompl : φ.toMeasure (↑W' : Set W)ᶜ = 0 := by
    rw [φ.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
      Set.disjoint_compl_right_iff_subset, hW'_def, Set.Finite.coe_toFinset]
  have hWsum1 : ∑ w ∈ W', (φ w).toReal = 1 := by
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
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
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
  have hqval : ∀ u ∈ U', ((φ.bind ψ) u).toReal = ∑ w ∈ W', (φ w).toReal * ((ψ w) u).toReal := by
    intro u _
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun w => ne_of_lt
      (lt_of_le_of_lt (mul_le_mul' (PMF.coe_le_one φ w) (PMF.coe_le_one (ψ w) u)) (by simp)))]
    simp_rw [ENNReal.toReal_mul]
    apply tsum_eq_sum
    intro w hw
    have : φ w = 0 := by
      by_contra h
      exact hw ((hW'_support w).mpr ((PMF.mem_support_iff _ _).mpr h))
    simp [this]
  have entropyφ : ProbabilityTheory.measureEntropy φ.toMeasure
      = ∑ w ∈ W', negMulLog ((φ w).toReal) := by
    rw [ProbabilityTheory.measureEntropy_of_isProbabilityMeasure_finite hWcompl]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  have entropyμ : ProbabilityTheory.measureEntropy (φ.bind ψ).toMeasure
      = ∑ u ∈ U', negMulLog (((φ.bind ψ) u).toReal) := by
    have hUcompl : (φ.bind ψ).toMeasure (↑U' : Set U)ᶜ = 0 := by
      rw [(φ.bind ψ).toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
        Set.disjoint_compl_right_iff_subset]
      exact hmixUsup
    rw [ProbabilityTheory.measureEntropy_of_isProbabilityMeasure_finite hUcompl]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  have entropyjoint : ProbabilityTheory.measureEntropy
      (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure
      = ∑ w ∈ W', ∑ u ∈ U', negMulLog ((φ w).toReal * ((ψ w) u).toReal) := by
    have hsub : (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).support
        ⊆ ((W' ×ˢ U' : Finset (W × U)) : Set (W × U)) := by
      rintro ⟨w, u⟩ hwu
      rw [PMF.mem_support_iff] at hwu
      rw [bindMap_apply] at hwu
      have hw0 : φ w ≠ 0 := fun h => hwu (by rw [h]; ring)
      have hu0 : (ψ w) u ≠ 0 := fun h => hwu (by rw [h]; ring)
      have hwmem : w ∈ W' := (hW'_support w).mpr ((PMF.mem_support_iff _ _).mpr hw0)
      have humem : u ∈ U' := hUsup w hwmem ((PMF.mem_support_iff _ _).mpr hu0)
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      exact ⟨hwmem, humem⟩
    have hAcompl : (φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure
        (↑(W' ×ˢ U') : Set (W × U))ᶜ = 0 := by
      rw [(φ.bind (fun w => (ψ w).map (fun u => (w, u)))).toMeasure_apply_eq_zero_iff
        (Finset.finite_toSet (W' ×ˢ U')).measurableSet.compl, Set.disjoint_compl_right_iff_subset]
      exact hsub
    rw [ProbabilityTheory.measureEntropy_of_isProbabilityMeasure_finite hAcompl,
      Finset.sum_product]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
    rw [MeasureTheory.Measure.real,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton (w, u)),
      bindMap_apply, ENNReal.toReal_mul]
  rw [ProbabilityTheory.measureMutualInfo_def, hfstMeasure, hsndMeasure, entropyφ, entropyμ,
    entropyjoint]
  have hjointsplit : ∀ w ∈ W', ∑ u ∈ U', negMulLog ((φ w).toReal * ((ψ w) u).toReal)
      = negMulLog ((φ w).toReal) + (φ w).toReal * ∑ u ∈ U', negMulLog (((ψ w) u).toReal) := by
    intro w hw
    simp_rw [negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hUsumw w hw, one_mul]
  rw [Finset.sum_congr rfl hjointsplit, Finset.sum_add_distrib]
  rw [show ∑ w ∈ W', negMulLog ((φ w).toReal) + ∑ u ∈ U', negMulLog (((φ.bind ψ) u).toReal)
        - (∑ w ∈ W', negMulLog ((φ w).toReal)
            + ∑ w ∈ W', (φ w).toReal * ∑ u ∈ U', negMulLog (((ψ w) u).toReal))
      = ∑ u ∈ U', negMulLog (((φ.bind ψ) u).toReal)
        - ∑ w ∈ W', (φ w).toReal * ∑ u ∈ U', negMulLog (((ψ w) u).toReal) from by ring]
  have hptwise : ∀ w ∈ W', ∀ u ∈ U', (φ w).toReal * (((ψ w) u).toReal *
      Real.log (((ψ w) u).toReal / ((φ.bind ψ) u).toReal))
      = (φ w).toReal * ((ψ w) u).toReal * Real.log ((ψ w) u).toReal
        - (φ w).toReal * ((ψ w) u).toReal * Real.log ((φ.bind ψ) u).toReal := by
    intro w hw u hu
    rcases eq_or_ne ((φ w).toReal) 0 with hpw0 | hpwne
    · simp [hpw0]
    rcases eq_or_ne (((ψ w) u).toReal) 0 with hqwu0 | hqwune
    · simp [hqwu0]
    have hqupos : 0 < ((φ.bind ψ) u).toReal := by
      rw [hqval u hu]
      have hpw_pos : 0 < (φ w).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpwne)
      have hqwu_pos : 0 < ((ψ w) u).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqwune)
      calc (0 : ℝ) < (φ w).toReal * ((ψ w) u).toReal := mul_pos hpw_pos hqwu_pos
        _ ≤ ∑ w' ∈ W', (φ w').toReal * ((ψ w') u).toReal :=
            Finset.single_le_sum
              (f := fun w' => (φ w').toReal * ((ψ w') u).toReal)
              (fun w' _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hw
    rw [Real.log_div hqwune (ne_of_gt hqupos)]
    ring
  have hnegmul : ∀ w ∈ W', ∀ u ∈ U', (φ w).toReal * ((ψ w) u).toReal * Real.log ((ψ w) u).toReal
      = -((φ w).toReal * negMulLog (((ψ w) u).toReal)) := by
    intro w _ u _
    unfold negMulLog; ring
  have hterm1 : ∑ w ∈ W', ∑ u ∈ U', (φ w).toReal * ((ψ w) u).toReal * Real.log ((ψ w) u).toReal
      = - ∑ w ∈ W', (φ w).toReal * ∑ u ∈ U', negMulLog (((ψ w) u).toReal) := by
    have step : ∀ w ∈ W', ∑ u ∈ U', (φ w).toReal * ((ψ w) u).toReal * Real.log ((ψ w) u).toReal
        = -((φ w).toReal * ∑ u ∈ U', negMulLog (((ψ w) u).toReal)) := by
      intro w hw
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun u hu => hnegmul w hw u hu)
    rw [Finset.sum_congr rfl step, Finset.sum_neg_distrib]
  have hterm2 : ∑ w ∈ W', ∑ u ∈ U', (φ w).toReal * ((ψ w) u).toReal *
      Real.log ((φ.bind ψ) u).toReal = - ∑ u ∈ U', negMulLog (((φ.bind ψ) u).toReal) := by
    have hswap : ∑ w ∈ W', ∑ u ∈ U', (φ w).toReal * ((ψ w) u).toReal *
        Real.log ((φ.bind ψ) u).toReal
        = ∑ u ∈ U', (∑ w ∈ W', (φ w).toReal * ((ψ w) u).toReal) *
            Real.log ((φ.bind ψ) u).toReal := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_mul]
    rw [hswap]
    have hlogq : ∀ u ∈ U', (∑ w ∈ W', (φ w).toReal * ((ψ w) u).toReal) *
        Real.log ((φ.bind ψ) u).toReal = -negMulLog (((φ.bind ψ) u).toReal) := by
      intro u hu
      rw [← hqval u hu]
      unfold negMulLog; ring
    rw [Finset.sum_congr rfl hlogq, Finset.sum_neg_distrib]
  have hRHS : ∑ w ∈ W', (φ w).toReal * ∑ u ∈ U', ((ψ w) u).toReal *
      Real.log (((ψ w) u).toReal / ((φ.bind ψ) u).toReal)
      = ∑ u ∈ U', negMulLog (((φ.bind ψ) u).toReal)
        - ∑ w ∈ W', (φ w).toReal * ∑ u ∈ U', negMulLog (((ψ w) u).toReal) := by
    have step1 : ∀ w ∈ W', (φ w).toReal * ∑ u ∈ U', ((ψ w) u).toReal *
        Real.log (((ψ w) u).toReal / ((φ.bind ψ) u).toReal)
        = ∑ u ∈ U', ((φ w).toReal * ((ψ w) u).toReal * Real.log ((ψ w) u).toReal
            - (φ w).toReal * ((ψ w) u).toReal * Real.log ((φ.bind ψ) u).toReal) := by
      intro w hw
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u hu => hptwise w hw u hu)
    rw [Finset.sum_congr rfl step1]
    simp_rw [Finset.sum_sub_distrib]
    rw [hterm1, hterm2]
    ring
  linarith [hRHS]

end PMF

namespace Vtlean.VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] (Γ : Vtlean.VTGraph V)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The explicit product formula for the joint law of `(X_1^v, X_{n+1}^v)`. -/
theorem jointPMF_apply (n : ℕ) (v w u : V) :
    (Γ.jointPMF n v) (w, u) = (Γ.stepPMF v) w * (Γ.walkPMF n w) u :=
  PMF.bindMap_apply (Γ.stepPMF v) (Γ.walkPMF n) w u

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- Union bound for the support of `walkPMF n` across `stepPMF v`'s support: it lies within
`Γ.ball v (n+1)`. -/
theorem union_support_walkPMF_finite (n : ℕ) (v : V) :
    (⋃ w ∈ (Γ.stepPMF v).support, (Γ.walkPMF n w).support).Finite := by
  have hstepsub : (Γ.stepPMF v).support ⊆ (Γ.neighborFinset v : Set V) := by
    rw [stepPMF, PMF.support_ofFinset]
    exact Set.inter_subset_left
  have hWv : (Γ.stepPMF v).support ⊆ Γ.ball v 1 := by
    intro w hw
    have hadj : Γ.Adj v w := (Γ.mem_neighborFinset v w).mp (hstepsub hw)
    show Γ.toSimpleGraph.dist v w ≤ 1
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  apply Set.Finite.subset (Γ.ball_finite v (n + 1))
  rintro u hu
  rw [Set.mem_iUnion₂] at hu
  obtain ⟨w, hw, hu⟩ := hu
  have hu_ball : u ∈ Γ.ball w n := Γ.support_walkPMF_subset_ball n w hu
  have hwv : w ∈ Γ.ball v 1 := hWv hw
  show Γ.toSimpleGraph.dist v u ≤ n + 1
  calc Γ.toSimpleGraph.dist v u ≤ Γ.toSimpleGraph.dist v w + Γ.toSimpleGraph.dist w u :=
        Γ.connected.dist_triangle
    _ ≤ 1 + n := by
        have h1 : Γ.toSimpleGraph.dist v w ≤ 1 := hwv
        have h2 : Γ.toSimpleGraph.dist w u ≤ n := hu_ball
        omega
    _ = n + 1 := by ring

/-- **The joint entropy identity**: `Hm[(X_1^v, X_{n+1}^v)] = H_1 + H_n`. -/
theorem entropyAt_join_eq (n : ℕ) (v : V) :
    ProbabilityTheory.measureEntropy (Γ.jointPMF n v).toMeasure
      = Γ.entropyAt 1 v + Γ.entropyAt n v := by
  have hkey := PMF.measureEntropy_bindMap_eq (Γ.stepPMF v) (Γ.walkPMF n)
    (Γ.support_stepPMF_finite v) (Γ.union_support_walkPMF_finite n v) (Γ.entropyAt n v)
    (fun w _ => Γ.entropyAt_indep_of_basepoint n w v)
  have h1 : Γ.entropyAt 1 v = ProbabilityTheory.measureEntropy (Γ.stepPMF v).toMeasure := by
    show ProbabilityTheory.measureEntropy (Γ.walkPMF 1 v).toMeasure = _
    rw [Γ.walkPMF_one]
  show ProbabilityTheory.measureEntropy
      ((Γ.stepPMF v).bind (fun w => (Γ.walkPMF n w).map (fun u => (w, u)))).toMeasure = _
  rw [hkey, h1]

/-- **The mutual-information identity**: `I[X_1^v ; X_{n+1}^v] = h(n)`. Combined with
`Vtlean.MutualInfoBound.mutualInfo_bound`'s `PMF.corollary18_bound` specialization, this gives
the graph-random-walk-specific mutual-info bound entirely in terms of `incrementalEntropy`. -/
theorem measureMutualInfo_jointPMF_eq (n : ℕ) (v : V) :
    ProbabilityTheory.measureMutualInfo (Γ.jointPMF n v).toMeasure = Γ.incrementalEntropy n v := by
  have hfst : MeasureTheory.Measure.map Prod.fst (Γ.jointPMF n v).toMeasure
      = (Γ.stepPMF v).toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_fst, Γ.jointPMF_map_fst]
  have hsnd : MeasureTheory.Measure.map Prod.snd (Γ.jointPMF n v).toMeasure
      = (Γ.walkPMF (n + 1) v).toMeasure := by
    rw [PMF.toMeasure_map _ _ measurable_snd, Γ.jointPMF_map_snd]
  have h1 : Γ.entropyAt 1 v = ProbabilityTheory.measureEntropy (Γ.stepPMF v).toMeasure := by
    show ProbabilityTheory.measureEntropy (Γ.walkPMF 1 v).toMeasure = _
    rw [Γ.walkPMF_one]
  have h2 : Γ.entropyAt (n + 1) v
      = ProbabilityTheory.measureEntropy (Γ.walkPMF (n + 1) v).toMeasure := rfl
  rw [ProbabilityTheory.measureMutualInfo_def, hfst, hsnd, ← h1, ← h2, Γ.entropyAt_join_eq]
  unfold Vtlean.VTGraph.incrementalEntropy
  ring

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The explicit product formula for the joint law of `(X_k^v, X_{k+1}^v)`. -/
theorem shiftedPairPMF_apply (k : ℕ) (v w u : V) :
    (Γ.shiftedPairPMF k v) (w, u) = (Γ.walkPMF k v) w * (Γ.stepPMF w) u :=
  PMF.bindMap_apply (Γ.walkPMF k v) Γ.stepPMF w u

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- Union bound for the support of `stepPMF` across `walkPMF k v`'s support: it lies within
`Γ.ball v (k+1)`. -/
theorem union_support_stepPMF_finite (k : ℕ) (v : V) :
    (⋃ w ∈ (Γ.walkPMF k v).support, (Γ.stepPMF w).support).Finite := by
  apply Set.Finite.subset (Γ.ball_finite v (k + 1))
  rintro u hu
  rw [Set.mem_iUnion₂] at hu
  obtain ⟨w, hw, hu⟩ := hu
  have hwball : w ∈ Γ.ball v k := Γ.support_walkPMF_subset_ball k v hw
  have hstepsub : (Γ.stepPMF w).support ⊆ (Γ.neighborFinset w : Set V) := by
    rw [stepPMF, PMF.support_ofFinset]
    exact Set.inter_subset_left
  have hadj : Γ.Adj w u := (Γ.mem_neighborFinset w u).mp (hstepsub hu)
  have hdist1 : Γ.toSimpleGraph.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  show Γ.toSimpleGraph.dist v u ≤ k + 1
  calc Γ.toSimpleGraph.dist v u ≤ Γ.toSimpleGraph.dist v w + Γ.toSimpleGraph.dist w u :=
        Γ.connected.dist_triangle
    _ ≤ k + 1 := by
        have h1 : Γ.toSimpleGraph.dist v w ≤ k := hwball
        have h2 : Γ.toSimpleGraph.dist w u ≤ 1 := by rw [hdist1]
        omega

/-- **The shifted-pair joint entropy identity**: `Hm[(X_k^v, X_{k+1}^v)] = H_k + H_1`. -/
theorem entropyAt_shiftedPair_eq (k : ℕ) (v : V) :
    ProbabilityTheory.measureEntropy (Γ.shiftedPairPMF k v).toMeasure
      = Γ.entropyAt k v + Γ.entropyAt 1 v := by
  have hkey := PMF.measureEntropy_bindMap_eq (Γ.walkPMF k v) Γ.stepPMF
    (Γ.support_walkPMF_finite k v) (Γ.union_support_stepPMF_finite k v) (Γ.entropyAt 1 v)
    (fun w _ => by
      have h1 : Γ.entropyAt 1 w = ProbabilityTheory.measureEntropy (Γ.stepPMF w).toMeasure := by
        show ProbabilityTheory.measureEntropy (Γ.walkPMF 1 w).toMeasure = _
        rw [Γ.walkPMF_one]
      rw [← h1]
      exact Γ.entropyAt_indep_of_basepoint 1 w v)
  show ProbabilityTheory.measureEntropy
      ((Γ.walkPMF k v).bind (fun w => (Γ.stepPMF w).map (fun u => (w, u)))).toMeasure = _
  rw [hkey]
  rfl

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The explicit product formula for the joint law of `(X_1^v, X_{n-1}^v, X_n^v)`. -/
theorem tripleJointPMF_apply (n : ℕ) (v w1 w2 w3 : V) :
    (Γ.tripleJointPMF n v) (w1, w2, w3)
      = (Γ.stepPMF v) w1 * (Γ.shiftedPairPMF (n - 2) w1) (w2, w3) :=
  PMF.bindMap_apply (Γ.stepPMF v) (Γ.shiftedPairPMF (n - 2)) w1 (w2, w3)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- Union bound for the support of `shiftedPairPMF (n-2)` across `stepPMF v`'s support: it
lies within `Γ.ball v n ×ˢ Γ.ball v n`. -/
theorem union_support_shiftedPairPMF_finite (n : ℕ) (hn : 2 ≤ n) (v : V) :
    (⋃ w1 ∈ (Γ.stepPMF v).support, (Γ.shiftedPairPMF (n - 2) w1).support).Finite := by
  apply Set.Finite.subset ((Γ.ball_finite v n).prod (Γ.ball_finite v n))
  rintro ⟨w2, w3⟩ hp
  rw [Set.mem_iUnion₂] at hp
  obtain ⟨w1, hw1, hp⟩ := hp
  rw [PMF.mem_support_iff, Γ.shiftedPairPMF_apply] at hp
  have hw2ne : (Γ.walkPMF (n - 2) w1) w2 ≠ 0 := fun h => hp (by rw [h]; ring)
  have hw3ne : (Γ.stepPMF w2) w3 ≠ 0 := fun h => hp (by rw [h]; ring)
  have hstepsub : (Γ.stepPMF v).support ⊆ (Γ.neighborFinset v : Set V) := by
    rw [stepPMF, PMF.support_ofFinset]
    exact Set.inter_subset_left
  have hw1ball : Γ.toSimpleGraph.dist v w1 ≤ 1 := by
    have hadj : Γ.Adj v w1 := (Γ.mem_neighborFinset v w1).mp (hstepsub hw1)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  have hw2ball : Γ.toSimpleGraph.dist w1 w2 ≤ n - 2 :=
    Γ.support_walkPMF_subset_ball (n - 2) w1 hw2ne
  have hstepsub' : (Γ.stepPMF w2).support ⊆ (Γ.neighborFinset w2 : Set V) := by
    rw [stepPMF, PMF.support_ofFinset]
    exact Set.inter_subset_left
  have hadj' : Γ.Adj w2 w3 :=
    (Γ.mem_neighborFinset w2 w3).mp (hstepsub' ((PMF.mem_support_iff _ _).mpr hw3ne))
  have hw3ball : Γ.toSimpleGraph.dist w2 w3 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'
  have hv2' : Γ.toSimpleGraph.dist v w2 ≤ n - 1 := by
    calc Γ.toSimpleGraph.dist v w2 ≤ Γ.toSimpleGraph.dist v w1 + Γ.toSimpleGraph.dist w1 w2 :=
          Γ.connected.dist_triangle
      _ ≤ n - 1 := by omega
  have hv2 : Γ.toSimpleGraph.dist v w2 ≤ n := by omega
  have hv3 : Γ.toSimpleGraph.dist v w3 ≤ n := by
    calc Γ.toSimpleGraph.dist v w3 ≤ Γ.toSimpleGraph.dist v w2 + Γ.toSimpleGraph.dist w2 w3 :=
          Γ.connected.dist_triangle
      _ ≤ n := by omega
  exact ⟨hv2, hv3⟩

/-- **The triple joint entropy identity**: `Hm[(X_1^v, X_{n-1}^v, X_n^v)] = 2 H_1 + H_{n-2}`. -/
theorem entropyAt_tripleJoint_eq (n : ℕ) (hn : 2 ≤ n) (v : V) :
    ProbabilityTheory.measureEntropy (Γ.tripleJointPMF n v).toMeasure
      = 2 * Γ.entropyAt 1 v + Γ.entropyAt (n - 2) v := by
  have : Countable V := Γ.countable v
  have hkey := PMF.measureEntropy_bindMap_eq (Γ.stepPMF v) (Γ.shiftedPairPMF (n - 2))
    (Γ.support_stepPMF_finite v) (Γ.union_support_shiftedPairPMF_finite n hn v)
    (Γ.entropyAt (n - 2) v + Γ.entropyAt 1 v)
    (fun w1 _ => by
      rw [Γ.entropyAt_shiftedPair_eq (n - 2) w1]
      congr 1
      · exact Γ.entropyAt_indep_of_basepoint (n - 2) w1 v
      · exact Γ.entropyAt_indep_of_basepoint 1 w1 v)
  have h1 : Γ.entropyAt 1 v = ProbabilityTheory.measureEntropy (Γ.stepPMF v).toMeasure := by
    show ProbabilityTheory.measureEntropy (Γ.walkPMF 1 v).toMeasure = _
    rw [Γ.walkPMF_one]
  unfold Vtlean.VTGraph.tripleJointPMF
  rw [hkey, h1]
  ring

/-- **Submodularity of entropy, applied to `(X_1^v, X_{n-1}^v, X_n^v)`**: bridges to Mathlib/PFR's
random-variable-based entropy submodularity `entropy_triple_add_entropy_le`
(`H[X,Y,Z] + H[Z] ≤ H[X,Z] + H[Y,Z]`) by taking `Ω = V × V × V` with the measure
`(tripleJointPMF n v).toMeasure`, and `X, Y, Z` the three coordinate projections *truncated to
agree with the identity on the (finite) support* — this truncation is what supplies the
`FiniteRange` instances PFR's machinery needs, without changing any of the entropy values (the
truncation only differs off a `μ`-null set). This is the "generalizing the two-point joint
distribution proof to three points" step, giving Eberhard–Manners' monotonicity of `h(n)`
without any explicit mention of conditional distributions. -/
theorem tripleJoint_submodular (n : ℕ) (hn : 2 ≤ n) (v : V) :
    ProbabilityTheory.measureEntropy (Γ.tripleJointPMF n v).toMeasure + Γ.entropyAt n v
      ≤ ProbabilityTheory.measureEntropy (Γ.jointPMF (n - 1) v).toMeasure
        + ProbabilityTheory.measureEntropy (Γ.shiftedPairPMF (n - 1) v).toMeasure := by
  classical
  have : Countable V := Γ.countable v
  set μ : MeasureTheory.Measure (V × V × V) := (Γ.tripleJointPMF n v).toMeasure with hμ_def
  set trunc : V × V × V → V × V × V :=
    fun p => if p ∈ (Γ.tripleJointPMF n v).support then p else (v, v, v) with htrunc_def
  have hSmeas : MeasurableSet (Γ.tripleJointPMF n v).support :=
    (Γ.support_tripleJointPMF_finite n v).measurableSet
  have htruncmeas : Measurable trunc := Measurable.ite hSmeas measurable_id measurable_const
  have hFRtrunc : FiniteRange trunc := by
    refine ⟨Set.Finite.subset
      ((Γ.support_tripleJointPMF_finite n v).insert (v, v, v)) ?_⟩
    rintro _ ⟨p, rfl⟩
    simp only [htrunc_def]
    split_ifs with h
    · exact Set.subset_insert _ _ h
    · exact Set.mem_insert _ _
  have hnull : μ ((Γ.tripleJointPMF n v).support)ᶜ = 0 := by
    rw [hμ_def, (Γ.tripleJointPMF n v).toMeasure_apply_eq_zero_iff hSmeas.compl]
    exact disjoint_compl_right
  have haeeq : trunc =ᵐ[μ] id := by
    have hmem : (Γ.tripleJointPMF n v).support ∈ MeasureTheory.ae μ :=
      MeasureTheory.mem_ae_iff.mpr hnull
    filter_upwards [hmem] with p hp
    simp only [htrunc_def, if_pos hp, id_eq]
  have hmapid : μ.map trunc = μ := by
    rw [MeasureTheory.Measure.map_congr haeeq, MeasureTheory.Measure.map_id]
  have hXmeas : Measurable (Prod.fst ∘ trunc) := measurable_fst.comp htruncmeas
  have hYmeas : Measurable ((fun p : V × V × V => p.2.1) ∘ trunc) :=
    (measurable_fst.comp measurable_snd : Measurable fun p : V × V × V => p.2.1).comp htruncmeas
  have hZmeas : Measurable ((fun p : V × V × V => p.2.2) ∘ trunc) :=
    (measurable_snd.comp measurable_snd : Measurable fun p : V × V × V => p.2.2).comp htruncmeas
  have hFRX : FiniteRange (Prod.fst ∘ trunc) := by
    refine ⟨?_⟩; rw [Set.range_comp]; exact hFRtrunc.finite.image Prod.fst
  have hFRY : FiniteRange ((fun p : V × V × V => p.2.1) ∘ trunc) := by
    refine ⟨?_⟩; rw [Set.range_comp]; exact hFRtrunc.finite.image _
  have hFRZ : FiniteRange ((fun p : V × V × V => p.2.2) ∘ trunc) := by
    refine ⟨?_⟩; rw [Set.range_comp]; exact hFRtrunc.finite.image _
  have : MeasureTheory.IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have hsub := ProbabilityTheory.entropy_triple_add_entropy_le (μ := μ) hXmeas hYmeas hZmeas
  simp only [ProbabilityTheory.entropy_def] at hsub
  have hXeq : (⟨Prod.fst ∘ trunc, (fun p : V × V × V => p.2.2) ∘ trunc⟩ : V × V × V → V × V)
      = (fun q : V × V × V => (q.1, q.2.2)) ∘ trunc := rfl
  have hYeq : (⟨(fun p : V × V × V => p.2.1) ∘ trunc, (fun p : V × V × V => p.2.2) ∘ trunc⟩
      : V × V × V → V × V) = (fun q : V × V × V => (q.2.1, q.2.2)) ∘ trunc := rfl
  have hXYZeq : (⟨Prod.fst ∘ trunc, ⟨(fun p : V × V × V => p.2.1) ∘ trunc,
      (fun p : V × V × V => p.2.2) ∘ trunc⟩⟩ : V × V × V → V × V × V) = trunc := by
    funext p; rfl
  rw [hXYZeq, hXeq, hYeq] at hsub
  have hfstsnd : Measurable (fun q : V × V × V => (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hsndsnd : Measurable (fun q : V × V × V => (q.2.1, q.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  have hsndsndonly : Measurable (fun p : V × V × V => p.2.2) := measurable_snd.comp measurable_snd
  have hZ_eq : μ.map ((fun p : V × V × V => p.2.2) ∘ trunc) = (Γ.walkPMF n v).toMeasure := by
    rw [← MeasureTheory.Measure.map_map hsndsndonly htruncmeas, hmapid, hμ_def,
      PMF.toMeasure_map (fun p : V × V × V => p.2.2) (Γ.tripleJointPMF n v) hsndsndonly,
      Γ.tripleJointPMF_map_thd n hn v]
  have hXZ_eq : μ.map ((fun q : V × V × V => (q.1, q.2.2)) ∘ trunc)
      = (Γ.jointPMF (n - 1) v).toMeasure := by
    rw [← MeasureTheory.Measure.map_map hfstsnd htruncmeas, hmapid, hμ_def,
      PMF.toMeasure_map (fun q : V × V × V => (q.1, q.2.2)) (Γ.tripleJointPMF n v) hfstsnd,
      Γ.tripleJointPMF_map_fst_thd n hn v]
  have hYZ_eq : μ.map ((fun q : V × V × V => (q.2.1, q.2.2)) ∘ trunc)
      = (Γ.shiftedPairPMF (n - 1) v).toMeasure := by
    rw [← MeasureTheory.Measure.map_map hsndsnd htruncmeas, hmapid, hμ_def,
      PMF.toMeasure_map (fun q : V × V × V => (q.2.1, q.2.2)) (Γ.tripleJointPMF n v) hsndsnd,
      Γ.tripleJointPMF_map_snd_thd n hn v]
  rw [hmapid, hZ_eq, hXZ_eq, hYZ_eq, hμ_def] at hsub
  show ProbabilityTheory.measureEntropy (Γ.tripleJointPMF n v).toMeasure + Γ.entropyAt n v
    ≤ ProbabilityTheory.measureEntropy (Γ.jointPMF (n - 1) v).toMeasure
      + ProbabilityTheory.measureEntropy (Γ.shiftedPairPMF (n - 1) v).toMeasure
  exact hsub

/-- **Eberhard–Manners, equation `(2.2)` and the subadditivity remark right after it**:
`h(n) ≥ 0`. This follows from PFR's `measureMutualInfo_nonneg` applied to `jointPMF n v`,
combined with the marginal identities `jointPMF_map_fst`/`jointPMF_map_snd` and the joint
entropy identity `entropyAt_join_eq` above — entirely without needing the general
conditional-entropy / Markov-identity machinery. -/
theorem incrementalEntropy_nonneg (n : ℕ) (v : V) : 0 ≤ Γ.incrementalEntropy n v := by
  have hfs : ProbabilityTheory.FiniteSupport (Γ.jointPMF n v).toMeasure :=
    PMF.finiteSupport_toMeasure _ (Γ.support_jointPMF_finite n v)
  have hnonneg : 0 ≤ ProbabilityTheory.measureMutualInfo (Γ.jointPMF n v).toMeasure :=
    ProbabilityTheory.measureMutualInfo_nonneg
  have hfst_entropy : ProbabilityTheory.measureEntropy
      ((Γ.jointPMF n v).toMeasure.map Prod.fst) = Γ.entropyAt 1 v := by
    rw [PMF.toMeasure_map Prod.fst (Γ.jointPMF n v) measurable_fst, Γ.jointPMF_map_fst]
    show ProbabilityTheory.measureEntropy (Γ.stepPMF v).toMeasure
        = ProbabilityTheory.measureEntropy (Γ.walkPMF 1 v).toMeasure
    rw [Γ.walkPMF_one]
  have hsnd_entropy : ProbabilityTheory.measureEntropy
      ((Γ.jointPMF n v).toMeasure.map Prod.snd) = Γ.entropyAt (n + 1) v := by
    rw [PMF.toMeasure_map Prod.snd (Γ.jointPMF n v) measurable_snd, Γ.jointPMF_map_snd]
    rfl
  rw [ProbabilityTheory.measureMutualInfo_def, hfst_entropy, hsnd_entropy,
    Γ.entropyAt_join_eq n v] at hnonneg
  show 0 ≤ Γ.entropyAt (n + 1) v - Γ.entropyAt n v
  linarith

/-- **Eberhard–Manners, monotonicity of `h(n)`** (Section 2, the paragraph after `(2.2)`): the
incremental entropy is non-increasing. In our indexing (`incrementalEntropy m v = h(m+1)`), this
is `h(m+1) ≤ h(m)` for `m ≥ 1`. Combines the closed-form entropies of `(X_1,X_{n-1},X_n)` and
`(X_{n-1},X_n)` (and `(X_1,X_n)`, via `entropyAt_join_eq`) with the submodularity bridge
`tripleJoint_submodular`: substituting them into
`H[X_1,X_{n-1},X_n] + H[X_n] ≤ H[X_1,X_n] + H[X_{n-1},X_n]` and simplifying (the `H_1` terms
cancel entirely) gives exactly `H_{n-2} + H_n ≤ 2 H_{n-1}`, i.e. `h(n) ≤ h(n-1)`. -/
theorem incrementalEntropy_antitone (m : ℕ) (hm : 1 ≤ m) (v : V) :
    Γ.incrementalEntropy m v ≤ Γ.incrementalEntropy (m - 1) v := by
  set n := m + 1 with hn_def
  have hn : 2 ≤ n := by omega
  have htriple := Γ.entropyAt_tripleJoint_eq n hn v
  have hpair := Γ.entropyAt_shiftedPair_eq (n - 1) v
  have hjoin := Γ.entropyAt_join_eq (n - 1) v
  have hsubmod := Γ.tripleJoint_submodular n hn v
  have hm1 : n - 1 = m := by omega
  have hm2 : n - 2 = m - 1 := by omega
  rw [hm1] at hpair hjoin hsubmod
  rw [hm2] at htriple
  have hcast : Γ.entropyAt n v = Γ.entropyAt (m + 1) v := by rw [hn_def]
  rw [hcast] at hsubmod
  have hcast2 : m - 1 + 1 = m := by omega
  show Γ.entropyAt (m + 1) v - Γ.entropyAt m v ≤ Γ.entropyAt (m - 1 + 1) v - Γ.entropyAt (m - 1) v
  rw [hcast2]
  linarith [htriple, hpair, hjoin, hsubmod]

end Vtlean.VTGraph
