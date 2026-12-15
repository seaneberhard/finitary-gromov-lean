import Vtlean.Finitary.AveragedEnergy
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Trace of finite-rank operators on an arbitrary Hilbert space

The trace is taken on the operator's range. For finite-rank operators it equals
the trace on any finite-dimensional subspace containing that range. None of the
results assume finite dimension of the ambient Hilbert space.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restriction to a subspace containing the entire range. -/
noncomputable def operatorOnSubspace (A : E →L[ℝ] E) (W : Submodule ℝ E)
    (h : LinearMap.range A.toLinearMap ≤ W) : W →ₗ[ℝ] W :=
  (A.toLinearMap.codRestrict W (fun x => h ⟨x, rfl⟩)).comp W.subtype

@[simp] theorem operatorOnSubspace_apply (A : E →L[ℝ] E) (W : Submodule ℝ E)
    (h : LinearMap.range A.toLinearMap ≤ W) (x : W) :
    (operatorOnSubspace A W h x : E) = A x := rfl

/-- Trace on the range. Its finite-rank hypotheses appear on the trace laws below. -/
noncomputable def finiteRankTrace (A : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ (LinearMap.range A.toLinearMap)
    (operatorOnSubspace A (LinearMap.range A.toLinearMap) le_rfl)

/-- Independence from the finite-dimensional containing subspace. -/
theorem finiteRankTrace_eq_subspace (A : E →L[ℝ] E) (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] (h : LinearMap.range A.toLinearMap ≤ W) :
    finiteRankTrace A = LinearMap.trace ℝ W (operatorOnSubspace A W h) := by
  have : FiniteDimensional ℝ (LinearMap.range A.toLinearMap) := Submodule.finiteDimensional_of_le h
  let f : W →ₗ[ℝ] LinearMap.range A.toLinearMap := A.toLinearMap.rangeRestrict.comp W.subtype
  let g : LinearMap.range A.toLinearMap →ₗ[ℝ] W := Submodule.inclusion h
  have hfg : f.comp g = operatorOnSubspace A (LinearMap.range A.toLinearMap) le_rfl := by ext x; rfl
  have hgf : g.comp f = operatorOnSubspace A W h := by ext x; rfl
  rw [finiteRankTrace, ← hfg, ← hgf]
  exact (LinearMap.trace_comp_comm' f g).symm

@[simp] theorem finiteRankTrace_zero : finiteRankTrace (0 : E →L[ℝ] E) = 0 := by
  have hr : LinearMap.range (0 : E →L[ℝ] E).toLinearMap ≤ (⊥ : Submodule ℝ E) := by simp
  rw [finiteRankTrace_eq_subspace _ ⊥ hr]
  have hz : operatorOnSubspace (0 : E →L[ℝ] E) ⊥ hr = 0 := by ext x
  rw [hz, map_zero]

/-- Additivity holds for finite-rank operators, not by assuming the whole space finite. -/
theorem finiteRankTrace_add (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    finiteRankTrace (A + B) = finiteRankTrace A + finiteRankTrace B := by
  let W := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
  have hAW : LinearMap.range A.toLinearMap ≤ W := le_sup_left
  have hBW : LinearMap.range B.toLinearMap ≤ W := le_sup_right
  have hsum : LinearMap.range (A + B).toLinearMap ≤ W := LinearMap.range_add_le _ _
  rw [finiteRankTrace_eq_subspace (A + B) W hsum,
    finiteRankTrace_eq_subspace A W hAW, finiteRankTrace_eq_subspace B W hBW]
  have he : operatorOnSubspace (A + B) W hsum =
      operatorOnSubspace A W hAW + operatorOnSubspace B W hBW := by ext x; rfl
  rw [he, map_add]

theorem finiteRankTrace_smul (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (c : ℝ) :
    finiteRankTrace (c • A) = c * finiteRankTrace A := by
  have h : LinearMap.range (c • A).toLinearMap ≤ LinearMap.range A.toLinearMap :=
    LinearMap.range_smul_le_range _ c
  rw [finiteRankTrace_eq_subspace (c • A) (LinearMap.range A.toLinearMap) h]
  have he : operatorOnSubspace (c • A) (LinearMap.range A.toLinearMap) h =
      c • operatorOnSubspace A (LinearMap.range A.toLinearMap) le_rfl := by ext x; rfl
  rw [he, map_smul]
  rfl

theorem finiteRankTrace_sum {ι : Type*} (T : Finset ι) (A : ι → E →L[ℝ] E)
    (hA : ∀ i ∈ T, FiniteDimensional ℝ (LinearMap.range (A i).toLinearMap)) :
    finiteRankTrace (∑ i ∈ T, A i) = ∑ i ∈ T, finiteRankTrace (A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        finiteRankTrace_add _ _ (hA i (by simp))
          (finiteDimensional_range_sum T A (fun j hj => hA j (Finset.mem_insert_of_mem hj))),
        ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))]

/-- A rank-one operator has finite range, including degenerate zero vectors. -/
theorem rankOne_finiteDimensional_range (x y : E) :
    FiniteDimensional ℝ (LinearMap.range (rankOne ℝ x y).toLinearMap) := by
  have h : LinearMap.range (rankOne ℝ x y).toLinearMap ≤ Submodule.span ℝ ({x} : Set E) := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact Submodule.finiteDimensional_of_le h

/-- The rank-one trace formula is valid in any ambient dimension. -/
theorem finiteRankTrace_rankOne (x y : E) : finiteRankTrace (rankOne ℝ x y) = ⟪y, x⟫_ℝ := by
  let W := Submodule.span ℝ ({x, y} : Set E)
  have : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.toFinite _)
  have hx : x ∈ W := Submodule.subset_span (by simp)
  have hy : y ∈ W := Submodule.subset_span (by simp)
  have hr : LinearMap.range (rankOne ℝ x y).toLinearMap ≤ W := by
    rintro _ ⟨z, rfl⟩
    exact W.smul_mem _ hx
  rw [finiteRankTrace_eq_subspace _ W hr]
  have he : operatorOnSubspace (rankOne ℝ x y) W hr =
      (rankOne ℝ (⟨x, hx⟩ : W) (⟨y, hy⟩ : W)).toLinearMap := by ext z; rfl
  rw [he, trace_rankOne]
  rfl

/-- Multiplying a rank-one operator on the left keeps a concrete rank-one form. -/
theorem finiteRankTrace_mul_rankOne (A : E →L[ℝ] E) (x y : E) :
    finiteRankTrace (A * rankOne ℝ x y) = ⟪y, A x⟫_ℝ := by
  have he : A * rankOne ℝ x y = rankOne ℝ (A x) y := by
    ext z
    simp [mul_apply_eq_comp, rankOne_apply]
  rw [he, finiteRankTrace_rankOne]

/-- Trace as a diagonal sum on any finite containing subspace. -/
theorem finiteRankTrace_eq_sum_inner {ι : Type*} [Fintype ι]
    (A : E →L[ℝ] E) (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (h : LinearMap.range A.toLinearMap ≤ W) (b : OrthonormalBasis ι ℝ W) :
    finiteRankTrace A = ∑ j, ⟪A (b j), (b j : E)⟫_ℝ := by
  rw [finiteRankTrace_eq_subspace A W h, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪(b j : E), A (b j)⟫_ℝ = _
  exact real_inner_comm _ _

/-- Positivity of finite-rank trace is proved by a finite orthonormal basis. -/
theorem finiteRankTrace_nonneg (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (hpos : A.IsPositive) :
    0 ≤ finiteRankTrace A := by
  rw [finiteRankTrace_eq_sum_inner A (LinearMap.range A.toLinearMap) le_rfl
    (stdOrthonormalBasis ℝ (LinearMap.range A.toLinearMap))]
  exact Finset.sum_nonneg (fun j _ => hpos.inner_nonneg_left _)

/-- Multiplication on the right preserves finite rank of the left factor. -/
theorem finiteDimensional_range_mul_left (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range (A * B).toLinearMap) :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range B.toLinearMap A.toLinearMap)

/-- Cyclicity for finite-rank operators, proved on a common finite containing space. -/
theorem finiteRankTrace_mul_comm (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    finiteRankTrace (A * B) = finiteRankTrace (B * A) := by
  let W := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
  have hAW : LinearMap.range A.toLinearMap ≤ W := le_sup_left
  have hBW : LinearMap.range B.toLinearMap ≤ W := le_sup_right
  have hAB : LinearMap.range (A * B).toLinearMap ≤ W :=
    (LinearMap.range_comp_le_range B.toLinearMap A.toLinearMap).trans hAW
  have hBA : LinearMap.range (B * A).toLinearMap ≤ W :=
    (LinearMap.range_comp_le_range A.toLinearMap B.toLinearMap).trans hBW
  rw [finiteRankTrace_eq_subspace (A * B) W hAB, finiteRankTrace_eq_subspace (B * A) W hBA]
  have hab : operatorOnSubspace (A * B) W hAB =
      (operatorOnSubspace A W hAW).comp (operatorOnSubspace B W hBW) := by ext x; rfl
  have hba : operatorOnSubspace (B * A) W hBA =
      (operatorOnSubspace B W hBW).comp (operatorOnSubspace A W hAW) := by ext x; rfl
  rw [hab, hba]
  exact LinearMap.trace_comp_comm' _ _

variable [CompleteSpace E]

/-- Orthogonal conjugation has finite range whenever the original operator does. -/
theorem operatorConjugation_finiteDimensional_range (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range (operatorConjugation U A).toLinearMap) := by
  let W := (LinearMap.range A.toLinearMap).map U.toLinearMap
  have hr : LinearMap.range (operatorConjugation U A).toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A (U.symm x), ⟨U.symm x, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hr

/-- Trace is invariant under actual orthogonal conjugation in any ambient dimension. -/
theorem finiteRankTrace_conjugation (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) :
    finiteRankTrace (operatorConjugation U A) = finiteRankTrace A := by
  let R := LinearMap.range A.toLinearMap
  let W := R.map U.toLinearMap
  let e : R ≃ₗ[ℝ] W := (U.submoduleMap R).toLinearEquiv
  have hr : LinearMap.range (operatorConjugation U A).toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A (U.symm x), ⟨U.symm x, rfl⟩, rfl⟩
  rw [finiteRankTrace_eq_subspace _ W hr]
  have he : operatorOnSubspace (operatorConjugation U A) W hr =
      e.conj (operatorOnSubspace A R le_rfl) := by
    ext x
    have hx : ((e.symm x : R) : E) = U.symm (x : E) := by
      apply U.injective
      change (e (e.symm x) : E) = U (U.symm (x : E))
      simp
    change U (A (U.symm (x : E))) = U (A ((e.symm x : R) : E))
    rw [hx]
  rw [he, LinearMap.trace_conj']
  rfl

section PMF
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Trace of an actual second moment is the expected squared norm. -/
theorem finiteRankTrace_secondMoment (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    finiteRankTrace (pmfSecondMoment p f) = ∫ x, ‖f x‖ ^ 2 ∂p.toMeasure := by
  rw [pmfSecondMoment_eq_sum p hp, finiteRankTrace_sum _ _ (fun x _ =>
    finiteDimensional_range_smul _ (rankOne_finiteDimensional_range (f x) (f x)) _)]
  simp_rw [finiteRankTrace_smul _ (rankOne_finiteDimensional_range _ _),
    finiteRankTrace_rankOne, real_inner_self_eq_norm_sq]
  exact (PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp) _).symm

/-- Trace commutes with finite-support expectations of finite-rank operators. -/
theorem finiteRankTrace_integral (p : PMF Ω) (hp : p.support.Finite) (A : Ω → E →L[ℝ] E)
    (hA : ∀ x, FiniteDimensional ℝ (LinearMap.range (A x).toLinearMap)) :
    finiteRankTrace (∫ x, A x ∂p.toMeasure) = ∫ x, finiteRankTrace (A x) ∂p.toMeasure := by
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp),
    finiteRankTrace_sum _ _ (fun x _ => finiteDimensional_range_smul _ (hA x) _)]
  simp_rw [finiteRankTrace_smul _ (hA _)]
  exact (PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp) _).symm

/-- Trace pairing with an actual second moment is an expected quadratic form. -/
theorem finiteRankTrace_mul_secondMoment (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    finiteRankTrace (A * pmfSecondMoment p f) = ∫ x, ⟪f x, A (f x)⟫_ℝ ∂p.toMeasure := by
  rw [pmfSecondMoment_eq_sum p hp, Finset.mul_sum]
  simp_rw [mul_smul_comm]
  rw [finiteRankTrace_sum _ _ (fun x _ => finiteDimensional_range_smul _
    (finiteDimensional_range_mul_left _ _ hA) _)]
  simp_rw [finiteRankTrace_smul _ (finiteDimensional_range_mul_left _ _ hA),
    finiteRankTrace_mul_rankOne]
  exact (PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp) _).symm

/-- Pairing a positive finite-rank operator with a second moment has nonnegative trace. -/
theorem finiteRankTrace_mul_secondMoment_nonneg (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (hpos : A.IsPositive)
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    0 ≤ finiteRankTrace (A * pmfSecondMoment p f) := by
  rw [finiteRankTrace_mul_secondMoment A hA p hp]
  exact integral_nonneg (fun x => hpos.inner_nonneg_right _)

end PMF

section Energy
open MeasureTheory
variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Seed normalization gives trace one for every translated energy operator. -/
theorem walkEnergyAt_trace_one (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (x : G) :
    finiteRankTrace (walkEnergyAt ρ S hS k x) = 1 := by
  rw [walkEnergyAt, finiteRankTrace_secondMoment _ (by simp), integral_uniform_generators]
  have hnorm (s : G) : ‖ρ (x * s) k - ρ x k‖ = ‖ρ s k - k‖ := by
    rw [map_mul]
    change ‖ρ x (ρ s k) - ρ x k‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  simpa only [hnorm, smul_eq_mul] using henergy

/-- The actual time-averaged energy has trace one at every positive time. -/
theorem averagedWalkEnergy_trace_one (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) {n : ℕ} (hn : 0 < n) :
    finiteRankTrace (averagedWalkEnergy ρ S hS k n) = 1 := by
  have hfinite (i : ℕ) : FiniteDimensional ℝ (LinearMap.range
      (∫ g, walkEnergyAt ρ S hS k g ∂(generatorWalk S hS i 1).toMeasure).toLinearMap) :=
    pmfIntegral_finiteDimensional_range _ (generatorWalk_support_finite S hS i 1) _
      (walkEnergyAt_finiteDimensional_range ρ S hS k)
  rw [averagedWalkEnergy, finiteRankTrace_smul _
    (finiteDimensional_range_sum _ _ (fun i _ => hfinite i)),
    finiteRankTrace_sum _ _ (fun i _ => hfinite i)]
  have hmean (i : ℕ) : finiteRankTrace
      (∫ g, walkEnergyAt ρ S hS k g ∂(generatorWalk S hS i 1).toMeasure) = 1 := by
    rw [finiteRankTrace_integral _ (generatorWalk_support_finite S hS i 1) _
      (walkEnergyAt_finiteDimensional_range ρ S hS k)]
    simp [walkEnergyAt_trace_one ρ S hS k henergy]
  simp_rw [hmean]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hn']

end Energy

end Vtlean.Finitary
