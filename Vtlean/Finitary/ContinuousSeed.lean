import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A continuous low-pass seed

We use complex Hilbert space operators because the pinned Mathlib supplies their
continuous functional calculus. All energy statements are real-valued. Restricting
scalars later gives the real Hilbert space needed by the manuscript.
-/

namespace Vtlean.Finitary

/-- On the nonnegative axis this is the triangular filter `max 0 (1 - t/ε)`.
The denominator formulation makes the action on the kernel algebraic. -/
noncomputable def lowPass (ε t : ℝ) : ℝ := 1 - t / max ε t

@[fun_prop] theorem continuous_lowPass {ε : ℝ} (hε : 0 < ε) : Continuous (lowPass ε) := by
  unfold lowPass
  exact continuous_const.sub (continuous_id.div (continuous_const.max continuous_id)
    (fun t => ne_of_gt (lt_of_lt_of_le hε (le_max_left _ _))))

theorem lowPass_bounds {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    0 ≤ lowPass ε t ∧ lowPass ε t ≤ 1 := by
  have hd : 0 < max ε t := hε.trans_le (le_max_left _ _)
  unfold lowPass
  constructor
  · have h := (div_le_one hd).mpr (le_max_right ε t); linarith
  · have h := div_nonneg ht hd.le; linarith

theorem lowPass_zero_of_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) :
    lowPass ε t = 0 := by
  simp [lowPass, max_eq_right ht, ne_of_gt (hε.trans_le ht)]

theorem lowPass_gap_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    ε * (1 - lowPass ε t) ≤ t := by
  have hd : 0 < max ε t := hε.trans_le (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_right (le_max_left ε t) ht
  dsimp [lowPass]
  rw [sub_sub_cancel, ← mul_div_assoc]
  exact (div_le_iff₀ hd).mpr (by nlinarith)

theorem lowPass_energy {ε t : ℝ} (hε : 0 < ε) :
    t * lowPass ε t ^ 2 ≤ ε * lowPass ε t ^ 2 := by
  rcases le_total t ε with ht | ht
  · exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  · simp [lowPass_zero_of_le hε ht]

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def lowPassOp (A : E →L[ℂ] E) (ε : ℝ) : E →L[ℂ] E :=
  cfc (lowPass ε) A

theorem lowPassOp_nonneg (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    0 ≤ lowPassOp A ε := by
  exact cfc_nonneg (fun t ht => (lowPass_bounds hε (spectrum_nonneg_of_nonneg hA ht)).1)

theorem lowPassOp_norm_le (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    ‖lowPassOp A ε‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro t ht
  obtain ⟨h0, h1⟩ := lowPass_bounds hε (spectrum_nonneg_of_nonneg hA ht)
  simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1

theorem lowPassOp_commute {A B : E →L[ℂ] E} (h : Commute A B) (ε : ℝ) :
    Commute (lowPassOp A ε) B := h.cfc_real _

/-- The estimate used for convolution by a finitely supported vector: if that
convolution commutes with `A`, applying the filter cannot increase its norm. -/
theorem lowPassOp_commuting_norm_le (A B : E →L[ℂ] E) {ε : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hcomm : Commute A B) (φ : E) :
    ‖B (lowPassOp A ε φ)‖ ≤ ‖B φ‖ := by
  have hc : lowPassOp A ε (B φ) = B (lowPassOp A ε φ) :=
    congrArg (fun T : E →L[ℂ] E => T φ) (lowPassOp_commute hcomm ε).eq
  rw [← hc]
  calc ‖lowPassOp A ε (B φ)‖ ≤ ‖lowPassOp A ε‖ * ‖B φ‖ := (lowPassOp A ε).le_opNorm _
    _ ≤ 1 * ‖B φ‖ := mul_le_mul_of_nonneg_right (lowPassOp_norm_le A hε hA) (norm_nonneg _)
    _ = ‖B φ‖ := one_mul _

theorem lowPassOp_gap_le (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    ε • (1 - lowPassOp A ε) ≤ A := by
  have hsa : IsSelfAdjoint A := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hcont : ContinuousOn (lowPass ε) (spectrum ℝ A) := (continuous_lowPass hε).continuousOn
  have h := cfc_mono (a := A) (f := fun t => ε * (1 - lowPass ε t)) (g := id)
    (fun t ht => lowPass_gap_le hε (spectrum_nonneg_of_nonneg hA ht))
    (continuous_const.mul (continuous_const.sub (continuous_lowPass hε))).continuousOn
    continuous_id.continuousOn
  change cfc (fun t => ε • (1 - lowPass ε t)) A ≤ cfc id A at h
  rw [cfc_smul ε (fun t => 1 - lowPass ε t) A (by fun_prop),
    cfc_sub (fun _ : ℝ => 1) (lowPass ε) A continuous_const.continuousOn hcont, cfc_const_one ℝ A hsa,
    cfc_id ℝ A hsa] at h
  exact h

/-- An explicit factorization, avoiding an eigenvector API for the functional calculus. -/
theorem lowPassOp_factor (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε)
    (hA : IsSelfAdjoint A) :
    lowPassOp A ε = 1 - cfc (fun t : ℝ => (max ε t)⁻¹) A * A := by
  have hc : Continuous (fun t : ℝ => (max ε t)⁻¹) :=
    (continuous_const.max continuous_id).inv₀
      (fun t => ne_of_gt (hε.trans_le (le_max_left _ _)))
  have heq : lowPass ε = fun t => 1 - (max ε t)⁻¹ * t := by
    funext t; dsimp [lowPass]; ring
  rw [lowPassOp, heq, cfc_sub (fun _ : ℝ => 1) (fun t => (max ε t)⁻¹ * t) A
    continuous_const.continuousOn (hc.mul continuous_id).continuousOn, cfc_const_one ℝ A hA,
    cfc_mul (fun t => (max ε t)⁻¹) (fun t => t) A hc.continuousOn continuous_id.continuousOn, cfc_id' ℝ A hA]

theorem lowPassOp_fix_kernel (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε)
    (hA : IsSelfAdjoint A) {x : E} (hx : A x = 0) : lowPassOp A ε x = x := by
  rw [lowPassOp_factor A hε hA]
  simp [hx]

omit [CompleteSpace E] in
/-- Loewner order implies the corresponding real quadratic-form inequality. -/
theorem re_inner_le_of_operator_le {A B : E →L[ℂ] E} (h : A ≤ B) (x : E) :
    (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re := by
  have hp := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left x
  change 0 ≤ (⟪(B - A) x, x⟫_ℂ).re at hp
  simpa only [sub_apply, inner_sub_left, Complex.sub_re,
    sub_nonneg] using hp

private theorem lowPassOp_energy_order (A : E →L[ℂ] E) {ε : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) :
    lowPassOp A ε * (A * lowPassOp A ε) ≤ ε • (lowPassOp A ε * lowPassOp A ε) := by
  have hsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hq := continuous_lowPass hε
  have h := cfc_mono (a := A)
    (f := fun t => lowPass ε t * (t * lowPass ε t))
    (g := fun t => ε • (lowPass ε t * lowPass ε t))
    (fun t _ => by simpa [smul_eq_mul, sq, mul_assoc, mul_left_comm] using lowPass_energy hε (t := t))
    (hq.mul (continuous_id.mul hq)).continuousOn
    (by fun_prop)
  rw [cfc_mul (lowPass ε) (fun t => t * lowPass ε t) A hq.continuousOn (continuous_id.mul hq).continuousOn,
    cfc_mul (fun t => t) (lowPass ε) A continuous_id.continuousOn hq.continuousOn, cfc_id' ℝ A hsa,
    cfc_smul ε (fun t => lowPass ε t * lowPass ε t) A (hq.mul hq).continuousOn,
    cfc_mul (lowPass ε) (lowPass ε) A hq.continuousOn hq.continuousOn] at h
  exact h

private theorem lowPassOp_laplacian_order (A : E →L[ℂ] E) {ε : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) :
    lowPassOp A ε * (A * (A * lowPassOp A ε)) ≤
      ε • (lowPassOp A ε * (A * lowPassOp A ε)) := by
  have hsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hq := continuous_lowPass hε
  have h := cfc_mono (a := A)
    (f := fun t => lowPass ε t * (t * (t * lowPass ε t)))
    (g := fun t => ε • (lowPass ε t * (t * lowPass ε t)))
    (fun t ht => by
      have hm := mul_le_mul_of_nonneg_left (lowPass_energy hε (t := t))
        (spectrum_nonneg_of_nonneg hA ht)
      simp only [smul_eq_mul]
      nlinarith only [hm])
    (hq.mul (continuous_id.mul (continuous_id.mul hq))).continuousOn
    (by fun_prop)
  rw [cfc_mul (lowPass ε) (fun t => t * (t * lowPass ε t)) A hq.continuousOn
      (continuous_id.mul (continuous_id.mul hq)).continuousOn,
    cfc_mul (fun t => t) (fun t => t * lowPass ε t) A continuous_id.continuousOn
      (continuous_id.mul hq).continuousOn,
    cfc_mul (fun t => t) (lowPass ε) A continuous_id.continuousOn hq.continuousOn, cfc_id' ℝ A hsa,
    cfc_smul ε (fun t => lowPass ε t * (t * lowPass ε t)) A
      (hq.mul (continuous_id.mul hq)).continuousOn,
    cfc_mul (lowPass ε) (fun t => t * lowPass ε t) A hq.continuousOn (continuous_id.mul hq).continuousOn,
    cfc_mul (fun t => t) (lowPass ε) A continuous_id.continuousOn hq.continuousOn, cfc_id' ℝ A hsa] at h
  exact h

/-- Every vector in the filter's range has the required upper energy cutoff. -/
theorem lowPassOp_energy_le (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (x : E) :
    (⟪A (lowPassOp A ε x), lowPassOp A ε x⟫_ℂ).re ≤ ε * ‖lowPassOp A ε x‖ ^ 2 := by
  have hs : ∀ u v, ⟪lowPassOp A ε u, v⟫_ℂ = ⟪u, lowPassOp A ε v⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (lowPassOp_nonneg A hε hA)).isSymmetric
  have hnorm (v : E) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have h := re_inner_le_of_operator_le (lowPassOp_energy_order A hε hA) x
  simp only [mul_apply_eq_comp, smul_apply,
    inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul] at h
  rw [hs (A (lowPassOp A ε x)) x, hs (lowPassOp A ε x) x, hnorm] at h
  exact h

/-- The Laplacian estimate needed after normalization. -/
theorem lowPassOp_laplacian_le (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (x : E) :
    ‖A (lowPassOp A ε x)‖ ^ 2 ≤ ε * (⟪A (lowPassOp A ε x), lowPassOp A ε x⟫_ℂ).re := by
  have hs : ∀ u v, ⟪lowPassOp A ε u, v⟫_ℂ = ⟪u, lowPassOp A ε v⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (lowPassOp_nonneg A hε hA)).isSymmetric
  have hnorm (v : E) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hsa : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have h := re_inner_le_of_operator_le (lowPassOp_laplacian_order A hε hA) x
  simp only [mul_apply_eq_comp, smul_apply,
    inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul] at h
  rw [hs (A (A (lowPassOp A ε x))) x, hs (A (lowPassOp A ε x)) x,
    hsa (A (lowPassOp A ε x)) (lowPassOp A ε x), hnorm] at h
  exact h

/-- A low-Rayleigh vector perpendicular to the kernel cannot be filtered entirely
into the kernel. The hypothesis is strict, so no separate nonzero hypothesis is needed. -/
theorem lowPassOp_laplacian_ne_zero (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (ψ : E) (horth : ∀ z, A z = 0 → ⟪z, ψ⟫_ℂ = 0)
    (hRayleigh : (⟪A ψ, ψ⟫_ℂ).re < ε * ‖ψ‖ ^ 2) :
    A (lowPassOp A ε ψ) ≠ 0 := by
  intro hzero
  have hsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hs : ∀ u v, ⟪lowPassOp A ε u, v⟫_ℂ = ⟪u, lowPassOp A ε v⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (lowPassOp_nonneg A hε hA)).isSymmetric
  have hfix := lowPassOp_fix_kernel A hε hsa hzero
  have hqzero : lowPassOp A ε ψ = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← hs, hfix]
    exact horth _ hzero
  have h := re_inner_le_of_operator_le (lowPassOp_gap_le A hε hA) ψ
  have hnorm : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  simp only [smul_apply, sub_apply, one_apply_eq_self, hqzero, sub_zero,
    inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul, hnorm] at h
  exact (not_lt_of_ge h) hRayleigh

/-- Positive energy of the filtered original vector, allowing a kernel component
in `φ`. Thus the original finitely supported cutoff can be filtered directly. -/
theorem lowPassOp_energy_pos (A : E →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (φ ψ : E) (hkernel : A φ = A ψ)
    (horth : ∀ z, A z = 0 → ⟪z, ψ⟫_ℂ = 0)
    (hRayleigh : (⟪A ψ, ψ⟫_ℂ).re < ε * ‖ψ‖ ^ 2) :
    0 < (⟪A (lowPassOp A ε φ), lowPassOp A ε φ⟫_ℂ).re := by
  have hc := lowPassOp_commute (Commute.refl A) ε
  have heq : A (lowPassOp A ε φ) = A (lowPassOp A ε ψ) := by
    have hcomm (x : E) : lowPassOp A ε (A x) = A (lowPassOp A ε x) :=
      congrArg (fun T : E →L[ℂ] E => T x) hc.eq
    rw [← hcomm, hkernel, hcomm]
  have hn : A (lowPassOp A ε φ) ≠ 0 := heq ▸ lowPassOp_laplacian_ne_zero A hε hA ψ horth hRayleigh
  have hnorm : 0 < ‖A (lowPassOp A ε φ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hb := lowPassOp_laplacian_le A hε hA φ
  nlinarith

/-- Commuting operators preserve the upper energy cutoff of a filtered seed. -/
theorem lowPassOp_energy_le_of_commute (A B : E →L[ℂ] E) {ε : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hcomm : Commute A B) (x : E) :
    (⟪A (B (lowPassOp A ε x)), B (lowPassOp A ε x)⟫_ℂ).re ≤
      ε * ‖B (lowPassOp A ε x)‖ ^ 2 := by
  have hc : lowPassOp A ε (B x) = B (lowPassOp A ε x) :=
    congrArg (fun T : E →L[ℂ] E => T x) (lowPassOp_commute hcomm ε).eq
  simpa only [hc] using lowPassOp_energy_le A hε hA (B x)

/-- A normalized seed, still the filter of a rescaled original vector. This is
important when the original vector has finite support for the convolution bound. -/
theorem exists_normalized_lowPass_seed (A : E →L[ℂ] E) {ε : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (φ ψ : E) (hkernel : A φ = A ψ)
    (horth : ∀ z, A z = 0 → ⟪z, ψ⟫_ℂ = 0)
    (hRayleigh : (⟪A ψ, ψ⟫_ℂ).re < ε * ‖ψ‖ ^ 2) :
    ∃ c : ℝ, 0 < c ∧
      2 * (⟪A (lowPassOp A ε (c • φ)), lowPassOp A ε (c • φ)⟫_ℂ).re = 1 ∧
      ‖A (lowPassOp A ε (c • φ))‖ ^ 2 ≤ ε / 2 ∧
      ∀ B : E →L[ℂ] E, Commute A B →
        (⟪A (B (lowPassOp A ε (c • φ))), B (lowPassOp A ε (c • φ))⟫_ℂ).re ≤
          ε * ‖B (lowPassOp A ε (c • φ))‖ ^ 2 := by
  let e := (⟪A (lowPassOp A ε φ), lowPassOp A ε φ⟫_ℂ).re
  have he : 0 < e := lowPassOp_energy_pos A hε hA φ ψ hkernel horth hRayleigh
  let c := (Real.sqrt (2 * e))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hsq : c ^ 2 * (2 * e) = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have henergy : (⟪A (lowPassOp A ε (c • φ)), lowPassOp A ε (c • φ)⟫_ℂ).re = c ^ 2 * e := by
    have hmap (T : E →L[ℂ] E) (y : E) : T (c • y) = c • T y :=
      (T.restrictScalars ℝ).map_smul c y
    simp only [hmap, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      Complex.smul_re, smul_eq_mul]
    change c * (c * e) = c ^ 2 * e
    ring
  have hnorm : 2 * (⟪A (lowPassOp A ε (c • φ)), lowPassOp A ε (c • φ)⟫_ℂ).re = 1 := by
    rw [henergy]; nlinarith [hsq]
  refine ⟨c, hc, hnorm, ?_, ?_⟩
  · have h := lowPassOp_laplacian_le A hε hA (c • φ)
    nlinarith [hnorm]
  · intro B hB
    exact lowPassOp_energy_le_of_commute A B hε hA hB (c • φ)

omit [CompleteSpace E] in
/-- Telescoping for a contraction; this replaces the estimate involving `‖k‖`.
The bound is in terms of the one-step defect alone. -/
theorem norm_sub_pow_apply_le (P : E →L[ℂ] E) (hP : ‖P‖ ≤ 1) (k : E) (n : ℕ) :
    ‖k - (P ^ n) k‖ ≤ (n : ℝ) * ‖k - P k‖ := by
  have hcontract (z : E) : ‖P z‖ ≤ ‖z‖ := by
    calc ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  induction n with
  | zero => simp
  | succ n ih =>
      have heq : k - (P ^ (n + 1)) k = (k - P k) + P (k - (P ^ n) k) := by
        rw [pow_succ', mul_apply_eq_comp, map_sub]
        abel
      rw [heq]
      calc ‖(k - P k) + P (k - (P ^ n) k)‖
          ≤ ‖k - P k‖ + ‖P (k - (P ^ n) k)‖ := norm_add_le _ _
        _ ≤ ‖k - P k‖ + (n : ℝ) * ‖k - P k‖ := by
          have h := (hcontract (k - (P ^ n) k)).trans ih
          linarith
        _ = ((n + 1 : ℕ) : ℝ) * ‖k - P k‖ := by push_cast; ring

omit [CompleteSpace E] in
theorem norm_pow_apply_le (P : E →L[ℂ] E) (hP : ‖P‖ ≤ 1) (k : E) (n : ℕ) :
    ‖(P ^ n) k‖ ≤ ‖k‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc ‖P ((P ^ n) k)‖ ≤ ‖P‖ * ‖(P ^ n) k‖ := P.le_opNorm _
        _ ≤ 1 * ‖(P ^ n) k‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
        _ ≤ ‖k‖ := by simpa using ih

/-- The cyclic-vector defect estimate using only an upper cutoff, with the
normalized energy as hypothesis. No bound on the norm of the seed occurs. -/
theorem lowPassOp_displacement_energy (A : E →L[ℂ] E) {ε : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hP : ‖1 - A‖ ≤ 1) (x : E)
    (henergy : 2 * (⟪A (lowPassOp A ε x), lowPassOp A ε x⟫_ℂ).re = 1) (n : ℕ) :
    let v := lowPassOp A ε x - ((1 - A) ^ n) (lowPassOp A ε x)
    2 * (⟪A v, v⟫_ℂ).re ≤ (n : ℝ) ^ 2 * ε ^ 2 := by
  let k := lowPassOp A ε x
  let v := k - ((1 - A) ^ n) k
  have hnorm : ‖v‖ ≤ (n : ℝ) * ‖A k‖ := by
    simpa only [sub_apply, one_apply_eq_self, sub_sub_cancel] using
      norm_sub_pow_apply_le (1 - A) hP k n
  have hsq : ‖v‖ ^ 2 ≤ (n : ℝ) ^ 2 * ‖A k‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
    simpa [mul_pow] using h
  have hAk : ‖A k‖ ^ 2 ≤ ε / 2 := by
    have h := lowPassOp_laplacian_le A hε hA x
    nlinarith [henergy]
  have hcomm : Commute A (1 - (1 - A) ^ n) :=
    (Commute.one_right A).sub_right (((Commute.one_right A).sub_right (Commute.refl A)).pow_right n)
  have hupper : (⟪A v, v⟫_ℂ).re ≤ ε * ‖v‖ ^ 2 := by
    simpa only [sub_apply, one_apply_eq_self] using
      lowPassOp_energy_le_of_commute A (1 - (1 - A) ^ n) hε hA hcomm x
  have hmul := mul_le_mul_of_nonneg_left hAk (sq_nonneg (n : ℝ))
  have hmul' := mul_le_mul_of_nonneg_left (hsq.trans hmul) hε.le
  change 2 * (⟪A v, v⟫_ℂ).re ≤ (n : ℝ) ^ 2 * ε ^ 2
  nlinarith

end Vtlean.Finitary
