import Vtlean.Finitary.GaussianMoments
import Vtlean.Finitary.BranchComparison
import Vtlean.Finitary.CovarianceWindow

/-! # Gaussian directional moments of projected Cayley walks

The projection may land in a finite-dimensional space while the ambient
representation is infinite-dimensional. Conditional moments retain the actual
branch mean and conjugated covariance. Window bounds therefore apply directly.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {G E F ι : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype ι]

noncomputable def projectedWalkGaussianMeasure (b : OrthonormalBasis ι ℝ F)
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) : Measure (ι → ℝ) :=
  finitePMFGaussianMeasure (generatorWalk S hS n 1) (generatorWalk_support_finite S hS n 1)
    (fun g j => b.repr (P (centeredOrbit ρ S hS n k g)) j)

noncomputable def projectedWalkBranchGaussianMeasure (b : OrthonormalBasis ι ℝ F)
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (s : G) : Measure (ι → ℝ) :=
  finitePMFGaussianMeasure (generatorWalk S hS n s) (generatorWalk_support_finite S hS n s)
    (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j)

theorem projectedWalkGaussianMeasure_linearTest_mean (b : OrthonormalBasis ι ℝ F)
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (v : F) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x
      ∂projectedWalkGaussianMeasure b P ρ S hS n k) = 0 := by
  unfold projectedWalkGaussianMeasure
  rw [show (0 : ι → ℝ) = (fun j => b.repr (0 : F) j) by ext j; simp,
    integral_finitePMFGaussianMeasure_orthonormal_linearTest]
  simp_rw [sub_zero, ← P.adjoint_inner_left]
  exact centeredOrbit_coefficient_mean_zero ρ S hS n k (P.adjoint v)

theorem projectedWalkBranchGaussianMeasure_linearTest_mean (b : OrthonormalBasis ι ℝ F)
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (v : F) (s : G) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x
      ∂projectedWalkBranchGaussianMeasure b P ρ S hS n k s) =
        ⟪v, P (walkBranchMean ρ S n k s)⟫ := by
  unfold projectedWalkBranchGaussianMeasure
  rw [show (0 : ι → ℝ) = (fun j => b.repr (0 : F) j) by ext j; simp,
    integral_finitePMFGaussianMeasure_orthonormal_linearTest]
  simp_rw [sub_zero, ← P.adjoint_inner_left]
  exact walkBranch_coefficient_mean ρ S hS n k (P.adjoint v) s

theorem projectedWalkGaussianMeasure_linearTest_secondMoment (b : OrthonormalBasis ι ℝ F)
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (v : F) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkGaussianMeasure b P ρ S hS n k) =
        ‖v‖ ^ 2 + ⟪walkCovariance ρ S hS n k (P.adjoint v), P.adjoint v⟫ := by
  unfold projectedWalkGaussianMeasure
  rw [show (0 : ι → ℝ) = (fun j => b.repr (0 : F) j) by ext j; simp,
    integral_finitePMFGaussianMeasure_orthonormal_linearTest_sq]
  simp_rw [sub_zero, ← P.adjoint_inner_left]
  rw [← pmfSecondMoment_inner _ (generatorWalk_support_finite S hS n 1)]
  rfl

theorem projectedWalkBranchGaussianMeasure_linearTest_secondMoment (b : OrthonormalBasis ι ℝ F)
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (v : F) (s : G) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkBranchGaussianMeasure b P ρ S hS n k s) =
        ‖v‖ ^ 2 + ⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k)
          (P.adjoint v), P.adjoint v⟫ + ⟪v, P (walkBranchMean ρ S n k s)⟫ ^ 2 := by
  unfold projectedWalkBranchGaussianMeasure
  rw [show (0 : ι → ℝ) = (fun j => b.repr (0 : F) j) by ext j; simp,
    integral_finitePMFGaussianMeasure_orthonormal_linearTest_sq]
  simp_rw [sub_zero, ← P.adjoint_inner_left]
  rw [walkBranch_coefficient_secondMoment]
  ring

/-- The exact moment formula turns the actual covariance norm into a ceiling. -/
theorem projectedWalkGaussianMeasure_secondMoment_le (b : OrthonormalBasis ι ℝ F)
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (v : F) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkGaussianMeasure b P ρ S hS n k) ≤
        ‖v‖ ^ 2 + ‖walkCovariance ρ S hS n k‖ * ‖P.adjoint v‖ ^ 2 := by
  rw [projectedWalkGaussianMeasure_linearTest_secondMoment]
  exact add_le_add (le_refl _) (inner_apply_le_opNorm_sq (walkCovariance ρ S hS n k) (P.adjoint v))

theorem projectedWalkBranchGaussianMeasure_secondMoment_le (b : OrthonormalBasis ι ℝ F)
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (v : F) (s : G) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkBranchGaussianMeasure b P ρ S hS n k s) ≤
        ‖v‖ ^ 2 + ‖walkCovariance ρ S hS n k‖ * ‖P.adjoint v‖ ^ 2 +
          ⟪v, P (walkBranchMean ρ S n k s)⟫ ^ 2 := by
  rw [projectedWalkBranchGaussianMeasure_linearTest_secondMoment, operatorConjugation_inner]
  have h := inner_apply_le_opNorm_sq (walkCovariance ρ S hS n k) ((ρ s).symm (P.adjoint v))
  rw [(ρ s).symm.norm_map] at h
  linarith

/-- The checked covariance-window estimate now bounds the smoothed law itself. -/
theorem projectedWalkGaussianMeasure_secondMoment_le_in_window
    (b : OrthonormalBasis ι ℝ F) (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (v : F) {lo hi K ε : ℝ}
    (hlo : 1 ≤ lo) (hK : 0 ≤ K)
    (hwindow : ‖geometricWalkEnergy ρ S hS k lo‖ ≤ K * ‖geometricWalkEnergy ρ S hS k hi‖)
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2)
    {m : ℕ} (hm : 2 ≤ m) (hml : lo ≤ (m : ℝ))
    (hsmall : (m : ℝ) * ε ≤ K * ‖geometricWalkEnergy ρ S hS k hi‖) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkGaussianMeasure b P ρ S hS m k) ≤
        ‖v‖ ^ 2 + (9 * (m : ℝ) * K * ‖geometricWalkEnergy ρ S hS k hi‖) *
          ‖P.adjoint v‖ ^ 2 := by
  apply (projectedWalkGaussianMeasure_secondMoment_le b P ρ S hS m k v).trans
  apply add_le_add (le_refl _)
  exact mul_le_mul_of_nonneg_right
    (walkCovariance_norm_le_in_window_absorbed ρ S hS k hlo hK hwindow hξ hm hml hsmall)
    (sq_nonneg _)

/-- The unsmoothed sharp comparison absorbs the conditional mean term using
the actual directional walk entropy, before Gaussian smoothing. -/
theorem projectedWalkBranchMean_sq_le_of_covariance_norm
    (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (v : F) {s : G} (hs : s ∈ S) {L : ℝ}
    (hP : ‖P.adjoint v‖ ≤ 1)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ⟪v, P (walkBranchMean ρ S n k s)⟫ ^ 2 ≤ (3 / 2 : ℝ) * L := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hprev
  have hP2 : ‖P.adjoint v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (P.adjoint v)]
  have hprev' : ‖walkCovariance ρ S hS n k‖ * ‖P.adjoint v‖ ^ 2 ≤ L :=
    (mul_le_mul_of_nonneg_left hP2 (norm_nonneg _)).trans (by simpa using hprev)
  have hnext' : ‖walkCovariance ρ S hS (n + 1) k‖ * ‖P.adjoint v‖ ^ 2 ≤ L :=
    (mul_le_mul_of_nonneg_left hP2 (norm_nonneg _)).trans (by simpa using hnext)
  have hq0 : ⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k)
      (P.adjoint v), P.adjoint v⟫ ≤ L := by
    rw [operatorConjugation_inner]
    have h := inner_apply_le_opNorm_sq (walkCovariance ρ S hS n k) ((ρ s).symm (P.adjoint v))
    rw [(ρ s).symm.norm_map] at h
    exact h.trans hprev'
  have hq1 := (inner_apply_le_opNorm_sq (walkCovariance ρ S hS (n + 1) k)
    (P.adjoint v)).trans hnext'
  have hmean := walkBranchMean_rankOne_quadratic ρ S hS n k (P.adjoint v) hs hD
  rw [P.adjoint_inner_left] at hmean
  have hD0 := generatorDirectionalEntropy_nonneg S hS (Nat.succ_pos n) hs
  have hsum : ⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k)
      (P.adjoint v), P.adjoint v⟫ +
      2 * ⟪walkCovariance ρ S hS (n + 1) k (P.adjoint v), P.adjoint v⟫ ≤ 3 * L := by
    linarith
  have h := hmean.trans (mul_le_mul_of_nonneg_left hsum hD0)
  have hscale := mul_le_mul_of_nonneg_right hD (show 0 ≤ 3 * L by positivity)
  linarith

/-- Both actual smoothed laws have a common moment ceiling. Unit Gaussian
noise contributes one; the checked branch comparison contributes `3 L / 2`. -/
theorem projectedWalkGaussianMeasure_common_secondMoment_ceiling
    (b : OrthonormalBasis ι ℝ F) (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) (v : F) {s : G} (hs : s ∈ S)
    {L : ℝ} (hv : ‖v‖ ≤ 1) (hP : ‖P.adjoint v‖ ≤ 1)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkBranchGaussianMeasure b P ρ S hS n k s) ≤ 1 + (5 / 2 : ℝ) * L ∧
    (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkGaussianMeasure b P ρ S hS (n + 1) k) ≤ 1 + (5 / 2 : ℝ) * L := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hprev
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hP2 : ‖P.adjoint v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (P.adjoint v)]
  have hprev' : ‖walkCovariance ρ S hS n k‖ * ‖P.adjoint v‖ ^ 2 ≤ L :=
    (mul_le_mul_of_nonneg_left hP2 (norm_nonneg _)).trans (by simpa using hprev)
  have hnext' : ‖walkCovariance ρ S hS (n + 1) k‖ * ‖P.adjoint v‖ ^ 2 ≤ L :=
    (mul_le_mul_of_nonneg_left hP2 (norm_nonneg _)).trans (by simpa using hnext)
  have hmean := projectedWalkBranchMean_sq_le_of_covariance_norm P ρ S hS n k v
    hs hP hprev hnext hD
  have hb := projectedWalkBranchGaussianMeasure_secondMoment_le b P ρ S hS n k v s
  have hu := projectedWalkGaussianMeasure_secondMoment_le b P ρ S hS (n + 1) k v
  constructor <;> linarith

/-- The moment ceiling gives a directional information lower bound for the
actual projected Gaussian branch and unconditional walk measures. -/
theorem projectedWalkBranchMean_gaussian_klDiv_bound
    (b : OrthonormalBasis ι ℝ F) (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) (v : F) {s : G} (hs : s ∈ S)
    {L : ℝ} (hv : ‖v‖ ≤ 1) (hP : ‖P.adjoint v‖ ≤ 1)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ⟪v, P (walkBranchMean ρ S n k s)⟫ ^ 2 ≤ (2 + 5 * L) *
      (InformationTheory.klDiv (projectedWalkBranchGaussianMeasure b P ρ S hS n k s)
        (projectedWalkGaussianMeasure b P ρ S hS (n + 1) k)).toReal := by
  obtain ⟨hb, hu⟩ := projectedWalkGaussianMeasure_common_secondMoment_ceiling
    b P ρ S hS n k v hs hv hP hprev hnext hD
  have h := finitePMFGaussianMeasure_linearTest_mean_bound_klDiv
    (generatorWalk S hS n s) (generatorWalk_support_finite S hS n s)
    (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j)
    (generatorWalk S hS (n + 1) 1) (generatorWalk_support_finite S hS (n + 1) 1)
    (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j)
    (fun j => b.repr v j) 0 (1 + (5 / 2 : ℝ) * L) hb hu
  change ((∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x
    ∂projectedWalkBranchGaussianMeasure b P ρ S hS n k s) -
    ∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x
    ∂projectedWalkGaussianMeasure b P ρ S hS (n + 1) k) ^ 2 ≤ _ at h
  rw [projectedWalkBranchGaussianMeasure_linearTest_mean,
    projectedWalkGaussianMeasure_linearTest_mean, sub_zero] at h
  change ⟪v, P (walkBranchMean ρ S n k s)⟫ ^ 2 ≤
    2 * (1 + (5 / 2 : ℝ) * L) *
    (InformationTheory.klDiv (projectedWalkBranchGaussianMeasure b P ρ S hS n k s)
      (projectedWalkGaussianMeasure b P ρ S hS (n + 1) k)).toReal at h
  convert h using 1
  ring

omit [CompleteSpace E] [CompleteSpace F] in
theorem projectedWalkBranchGaussian_klDiv_ne_top
    (b : OrthonormalBasis ι ℝ F) (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) (s : G) :
    InformationTheory.klDiv (projectedWalkBranchGaussianMeasure b P ρ S hS n k s)
      (projectedWalkGaussianMeasure b P ρ S hS (n + 1) k) ≠ ⊤ :=
  finitePMFGaussianMeasure_klDiv_ne_top _ _ _ _ _ _

/-- Testing in the normalized projected branch-mean direction gives an actual
norm-information bound. The zero-mean case is included, and no finite-dimensional
assumption is imposed on the ambient representation. -/
theorem orthogonalWalkBranchMean_gaussian_klDiv_bound
    (V : Submodule ℝ E) [CompleteSpace V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) {s : G} (hs : s ∈ S) {L : ℝ}
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 ≤ (2 + 5 * L) *
      (InformationTheory.klDiv
        (projectedWalkBranchGaussianMeasure b V.orthogonalProjectionOnto ρ S hS n k s)
        (projectedWalkGaussianMeasure b V.orthogonalProjectionOnto ρ S hS (n + 1) k)).toReal := by
  let q := V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)
  have hL : 0 ≤ L := (norm_nonneg _).trans hprev
  by_cases hq : q = 0
  · change ‖q‖ ^ 2 ≤ _
    rw [hq, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · let v : V := ‖q‖⁻¹ • q
    have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hv : ‖v‖ = 1 := by
      change ‖‖q‖⁻¹ • q‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg q)]
      exact inv_mul_cancel₀ hn
    have hP : ‖(V.orthogonalProjectionOnto : E →L[ℝ] V).adjoint v‖ ≤ 1 := by
      rw [V.adjoint_orthogonalProjectionOnto]
      simpa using hv.le
    have hinner : ⟪v, q⟫ = ‖q‖ := by
      simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    have h := projectedWalkBranchMean_gaussian_klDiv_bound b V.orthogonalProjectionOnto
      ρ S hS n k v hs hv.le hP hprev hnext hD
    change ⟪v, q⟫ ^ 2 ≤ _ at h
    rw [hinner] at h
    exact h

/-- The actual covariance-window theorem supplies the moment budget in the
orthogonal projected norm-information estimate. Scale assumptions are explicit. -/
theorem orthogonalWalkBranchMean_gaussian_klDiv_bound_in_window
    (V : Submodule ℝ E) [CompleteSpace V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    {lo hi K ε : ℝ} (hlo : 1 ≤ lo) (hK : 0 ≤ K)
    (hwindow : ‖geometricWalkEnergy ρ S hS k lo‖ ≤ K * ‖geometricWalkEnergy ρ S hS k hi‖)
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2)
    {n : ℕ} (hn : 2 ≤ n) (hnlo : lo ≤ (n : ℝ))
    (hsmall : ((n + 1 : ℕ) : ℝ) * ε ≤ K * ‖geometricWalkEnergy ρ S hS k hi‖)
    {s : G} (hs : s ∈ S)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 ≤
      (2 + 45 * ((n + 1 : ℕ) : ℝ) * K * ‖geometricWalkEnergy ρ S hS k hi‖) *
      (InformationTheory.klDiv
        (projectedWalkBranchGaussianMeasure b V.orthogonalProjectionOnto ρ S hS n k s)
        (projectedWalkGaussianMeasure b V.orthogonalProjectionOnto ρ S hS (n + 1) k)).toReal := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have hnn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hsmall' := (mul_le_mul_of_nonneg_right hnn hε).trans hsmall
  have hprev := walkCovariance_norm_le_in_window_absorbed ρ S hS k hlo hK hwindow hξ
    hn hnlo hsmall'
  have hnext := walkCovariance_norm_le_in_window_absorbed ρ S hS k hlo hK hwindow hξ
    (show 2 ≤ n + 1 by omega) (hnlo.trans hnn) hsmall
  have hscale : 0 ≤ 9 * K * ‖geometricWalkEnergy ρ S hS k hi‖ := by positivity
  have hprev' : ‖walkCovariance ρ S hS n k‖ ≤
      9 * ((n + 1 : ℕ) : ℝ) * K * ‖geometricWalkEnergy ρ S hS k hi‖ := by
    have h := mul_le_mul_of_nonneg_right hnn hscale
    nlinarith
  have h := orthogonalWalkBranchMean_gaussian_klDiv_bound V b ρ S hS n k hs hprev' hnext hD
  convert h using 1
  ring

end Vtlean.Finitary
