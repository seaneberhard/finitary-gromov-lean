import Vtlean.Finitary.CompressionEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A quantitative gap threshold for a trace-one positive spectrum

Finite interval length excludes small neighborhoods of the large eigenvalues.
The small eigenvalues and the zero eigenspace are separated directly.
-/

namespace Vtlean.Finitary

open MeasureTheory
open scoped ENNReal

/-- A finite collection of open neighborhoods cannot cover a longer interval. -/
theorem exists_interval_point_away {ι : Type*} (T : Finset ι) (μ : ι → ℝ)
    {a b r : ℝ} (hr : 0 ≤ r) (hlen : (T.card : ℝ) * (2 * r) < b - a) :
    ∃ t ∈ Set.Icc a b, ∀ j ∈ T, r ≤ |t - μ j| := by
  classical
  let C := ⋃ j ∈ T, Set.Ioo (μ j - r) (μ j + r)
  have hvol : volume C ≤ ENNReal.ofReal ((T.card : ℝ) * (2 * r)) := by
    calc volume C ≤ ∑ j ∈ T, volume (Set.Ioo (μ j - r) (μ j + r)) :=
        measure_biUnion_finset_le T _
      _ = _ := by
        simp only [Real.volume_Ioo, show ∀ j, μ j + r - (μ j - r) = 2 * r by intro j; ring]
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg T.card)]
  have hnsub : ¬ Set.Icc a b ⊆ C := by
    intro hsub
    have hle := (measure_mono hsub).trans hvol
    rw [Real.volume_Icc] at hle
    have hlt : ENNReal.ofReal ((T.card : ℝ) * (2 * r)) < ENNReal.ofReal (b - a) :=
      ENNReal.ofReal_lt_ofReal_iff (by nlinarith [mul_nonneg (Nat.cast_nonneg T.card) (show 0 ≤ 2 * r by positivity)]) |>.mpr hlen
    exact (not_lt_of_ge hle) hlt
  obtain ⟨t, ht, htC⟩ := Set.not_subset.mp hnsub
  refine ⟨t, ht, ?_⟩
  intro j hj
  by_contra h
  have hd := abs_lt.mp (lt_of_not_ge h)
  apply htC
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, by constructor <;> linarith⟩⟩

/-- Trace bounds the number of eigenvalues above half the threshold scale. -/
theorem card_large_eigenvalues_bound {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hsum : ∑ j, μ j ≤ 1) (a : ℝ) :
    let T := Finset.univ.filter (fun j => a / 2 ≤ μ j)
    (T.card : ℝ) * a ≤ 2 := by
  classical
  dsimp only
  let T := Finset.univ.filter (fun j => a / 2 ≤ μ j)
  have h : (T.card : ℝ) * (a / 2) ≤ 1 := by
    calc (T.card : ℝ) * (a / 2) = ∑ _j ∈ T, a / 2 := by simp
      _ ≤ ∑ j ∈ T, μ j := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j, μ j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ T) (fun j _ _ => hμ j)
      _ ≤ 1 := hsum
  change (T.card : ℝ) * a ≤ 2
  linarith

/-- There is a threshold in `[a,2a]` at distance at least `a²/8` from
all the eigenvalues, including the additional zero eigenvalue. -/
theorem exists_trace_one_gap_threshold {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hsum : ∑ j, μ j ≤ 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ t ∈ Set.Icc a (2 * a), a ^ 2 / 8 ≤ |t| ∧ ∀ j, a ^ 2 / 8 ≤ |t - μ j| := by
  classical
  let T := Finset.univ.filter (fun j => a / 2 ≤ μ j)
  have hc : (T.card : ℝ) * a ≤ 2 := card_large_eigenvalues_bound μ hμ hsum a
  have hmul := mul_le_mul_of_nonneg_right hc ha.le
  have hlen : (T.card : ℝ) * (2 * (a ^ 2 / 8)) < 2 * a - a := by nlinarith
  obtain ⟨t, ht, hgap⟩ := exists_interval_point_away T μ (by positivity) hlen
  have htlo : a ≤ t := ht.1
  have ha2 : a ^ 2 ≤ a := by nlinarith
  refine ⟨t, ht, ?_, ?_⟩
  · rw [abs_of_pos (ha.trans_le ht.1)]
    nlinarith
  · intro j
    by_cases hj : j ∈ T
    · exact hgap j hj
    · have hj' : μ j < a / 2 := lt_of_not_ge (by simpa only [T, Finset.mem_filter,
        Finset.mem_univ, true_and] using hj)
      rw [abs_of_pos (by linarith : 0 < t - μ j)]
      nlinarith

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A gap threshold and its actual threshold projection are chosen together.
The eigenbasis, its eigenvalues, and the projection action are exposed for
subsequent movement estimates. -/
theorem exists_gap_spectral_projection (A : E →L[ℝ] E) (hA : A.IsPositive)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hAW : LinearMap.range A.toLinearMap ≤ W) (htrace : finiteRankTrace A = 1)
    {a θ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hθ : 0 < θ) :
    ∃ t ∈ Set.Icc a (2 * a), ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W,
      ∃ μ : Fin (Module.finrank ℝ W) → ℝ,
      (∀ j, A (b j) = μ j • (b j : E)) ∧ (∀ j, 0 ≤ μ j) ∧
      a ^ 2 / 8 ≤ |t| ∧ (∀ j, a ^ 2 / 8 ≤ |t - μ j|) ∧
      ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
        U ≤ W ∧ A * U.starProjection = U.starProjection * A ∧
        (Module.finrank ℝ U : ℝ) ≤ 1 / t ∧
        (∀ j, U.starProjection (b j : E) = if t ≤ μ j then (b j : E) else 0) ∧
        ∀ x : W, ⟪(1 - U.starProjection) x, (x : E)⟫_ℝ ≤
          (t + θ) * ⟪positiveResolvent A θ x, (x : E)⟫_ℝ := by
  let L := operatorOnSubspace A W hAW
  have hp : L.IsPositive := operatorOnSubspace_positive A hA W hAW
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let μ := hp.isSymmetric.eigenvalues rfl
  have he (j) : A (b j) = μ j • (b j : E) :=
    congrArg (fun x : W => (x : E)) (hp.isSymmetric.apply_eigenvectorBasis rfl j)
  have hμ (j) : 0 ≤ μ j := hp.nonneg_eigenvalues rfl j
  have hsum : ∑ j, μ j = 1 := by
    have h := finiteRankTrace_eq_sum_inner A W hAW b
    simp_rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ∀ j, ‖(b j : E)‖ = 1 from fun j => b.norm_eq_one j, one_pow, mul_one] at h
    exact h.symm.trans htrace
  obtain ⟨t, ht, hz, hgap⟩ := exists_trace_one_gap_threshold μ hμ hsum.le ha ha1
  obtain ⟨U, hU, hUW, hcomm, hdim, hQ, hdom⟩ :=
    exists_spectral_threshold_projection_of_basis A hA W hAW b μ he hμ (ha.trans_le ht.1) hθ
  rw [htrace] at hdim
  exact ⟨t, ht, b, μ, he, hμ, hz, hgap, U, hU, hUW, hcomm, hdim, hQ, hdom⟩

/-- Eigenvalues on opposite sides of a gap threshold have twice the gap separation. -/
theorem gap_threshold_cross_eigenvalues {t u v r : ℝ} (hu : u < t) (hv : t ≤ v)
    (hgu : r ≤ |t - u|) (hgv : r ≤ |t - v|) : 2 * r ≤ v - u := by
  rw [abs_of_nonneg (by linarith)] at hgu
  rw [abs_of_nonpos (by linarith)] at hgv
  linarith

omit [CompleteSpace E] in
/-- The matrix coefficient of a commutator is exactly the eigenvalue difference
 times the movement coefficient. No finite-dimensional assumption is required. -/
theorem eigenvector_commutator_coefficient (A T : E →L[ℝ] E) (hA : A.IsSymmetric)
    (v w : E) {μ ν : ℝ} (hv : A v = μ • v) (hw : A w = ν • w) :
    ⟪w, (T * A - A * T) v⟫_ℝ = (μ - ν) * ⟪w, T v⟫_ℝ := by
  have hs : ⟪w, A (T v)⟫_ℝ = ⟪A w, T v⟫_ℝ := (hA w (T v)).symm
  simp only [sub_apply, mul_apply_eq_comp, inner_sub_right, hv, map_smul, real_inner_smul_right]
  rw [hs, hw, real_inner_smul_left]
  ring

omit [CompleteSpace E] in
/-- Squared crossing coefficients are controlled by squared commutator
coefficients with the exact twice-gap factor. -/
theorem spectral_gap_coefficient_bound (A T : E →L[ℝ] E) (hA : A.IsSymmetric)
    (v w : E) {μ ν t r : ℝ} (hv : A v = μ • v) (hw : A w = ν • w)
    (hr : 0 ≤ r) (hν : ν < t) (hμ : t ≤ μ)
    (hgν : r ≤ |t - ν|) (hgμ : r ≤ |t - μ|) :
    (2 * r) ^ 2 * ⟪w, T v⟫_ℝ ^ 2 ≤ ⟪w, (T * A - A * T) v⟫_ℝ ^ 2 := by
  have hgap := gap_threshold_cross_eigenvalues hν hμ hgν hgμ
  have hs := pow_le_pow_left₀ (show 0 ≤ 2 * r by positivity) hgap 2
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg ⟪w, T v⟫_ℝ)
  rw [eigenvector_commutator_coefficient A T hA v w hv hw]
  simpa only [mul_pow] using hm

end Vtlean.Finitary
