import Vtlean.Finitary.DirectionalEntropy
import Vtlean.PinskerBound

/-!
# The sharp relative-entropy Cauchy–Schwarz inequality

The coefficients are `2/3` for the first law and `4/3` for the reference law.
The scalar logarithm inequality is proved directly by two monotonicity arguments.
-/

namespace Vtlean.Finitary

private noncomputable def sharpKLphi (x : ℝ) : ℝ :=
  2 * (x + 2) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2

private noncomputable def sharpKLpsi (x : ℝ) : ℝ :=
  4 * (x + 1) * Real.log x - 8 * x + 8

private lemma sharpKL_deriv_congr {f g : ℝ → ℝ} {a b x : ℝ}
    (h : HasDerivAt f a x) (he : ∀ y, g y = f y) (ha : b = a) : HasDerivAt g b x := by
  rw [ha]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall he)

private lemma sharpKLphi_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt sharpKLphi (sharpKLpsi x) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  have hid := hasDerivAt_id x
  have hB := ((hid.mul hlog).sub hid).add_const (1 : ℝ)
  have hA := (hid.add_const (2 : ℝ)).const_mul (2 : ℝ)
  have hsq := ((hid.sub_const (1 : ℝ)).pow 2).const_mul (3 : ℝ)
  apply sharpKL_deriv_congr ((hA.mul hB).sub hsq)
  · intro y
    rfl
  · dsimp [sharpKLpsi]
    rw [mul_inv_cancel₀ hx.ne']
    ring

private lemma sharpKLpsi_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt sharpKLpsi (4 * Real.log x + 4 * x⁻¹ - 4) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  have hid := hasDerivAt_id x
  have hraw := ((((hid.add_const (1 : ℝ)).mul hlog).const_mul (4 : ℝ)).sub
    (hid.const_mul (8 : ℝ))).add_const (8 : ℝ)
  apply sharpKL_deriv_congr hraw
  · intro y
    dsimp [sharpKLpsi]
    ring
  · dsimp only [id_eq]
    have he := mul_inv_cancel₀ hx.ne'
    nlinarith

private lemma sharpKLpsi_deriv_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ 4 * Real.log x + 4 * x⁻¹ - 4 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

private lemma sharpKLpsi_monotone : MonotoneOn sharpKLpsi (Set.Ioi (0 : ℝ)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0 : ℝ))
  · exact fun x hx => (sharpKLpsi_deriv hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (sharpKLpsi_deriv hx).hasDerivWithinAt
  · rw [interior_Ioi]
    exact fun x hx => sharpKLpsi_deriv_nonneg hx

private lemma sharpKLpsi_nonpos {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : sharpKLpsi x ≤ 0 := by
  have h := sharpKLpsi_monotone hx (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hx1
  simpa [sharpKLpsi] using h

private lemma sharpKLpsi_nonneg {x : ℝ} (hx1 : 1 ≤ x) : 0 ≤ sharpKLpsi x := by
  have h := sharpKLpsi_monotone (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (one_pos.trans_le hx1) hx1
  simpa [sharpKLpsi] using h

private lemma sharpKLphi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ sharpKLphi x := by
  have hleft : AntitoneOn sharpKLphi (Set.Ioc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (0 : ℝ) 1)
    · exact fun y hy => (sharpKLphi_deriv hy.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun y hy => (sharpKLphi_deriv hy.1).hasDerivWithinAt
    · rw [interior_Ioc]
      exact fun y hy => sharpKLpsi_nonpos hy.1 hy.2.le
  have hright : MonotoneOn sharpKLphi (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    · exact fun y hy => (sharpKLphi_deriv (one_pos.trans_le hy)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun y hy => (sharpKLphi_deriv (one_pos.trans hy)).hasDerivWithinAt
    · rw [interior_Ici]
      exact fun y hy => sharpKLpsi_nonneg hy.le
  rcases le_total x 1 with h | h
  · have he := hleft ⟨hx, h⟩ ⟨one_pos, le_rfl⟩ h
    simpa [sharpKLphi] using he
  · have he := hright (by simp : (1 : ℝ) ∈ Set.Ici 1) h h
    simpa [sharpKLphi] using he

/-- The sharp scalar inequality before division, including the exact factor three. -/
theorem sharpKL_log_bound {x : ℝ} (hx : 0 < x) :
    3 * (x - 1) ^ 2 ≤ 2 * (x + 2) * (x * Real.log x - x + 1) := by
  have h := sharpKLphi_nonneg hx
  dsimp [sharpKLphi] at h
  linarith

/-- Weighted pointwise inequality; zero masses are treated explicitly. -/
theorem sharpKL_mass_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (habs : q = 0 → p = 0) :
    (p - q) ^ 2 / (p + 2 * q) ≤ (2 / 3 : ℝ) * (p * Real.log (p / q) - p + q) := by
  rcases hq.eq_or_lt with hq0 | hqpos
  · rw [← hq0, habs hq0.symm]
    norm_num
  rcases hp.eq_or_lt with hp0 | hppos
  · rw [← hp0]
    simp only [zero_sub, neg_sq, zero_add, zero_div, zero_mul, sub_zero]
    rw [div_le_iff₀ (by positivity : 0 < 2 * q)]
    nlinarith [sq_nonneg q]
  · have h := sharpKL_log_bound (div_pos hppos hqpos)
    rw [div_le_iff₀ (by positivity : 0 < p + 2 * q)]
    have hqne := hqpos.ne'
    field_simp at h
    nlinarith [h]

/-- The manuscript's sharp scalar relative-entropy Cauchy–Schwarz inequality
for finite probability weights. -/
theorem sharpKL_finite_cauchySchwarz {Ω : Type*} (T : Finset Ω) (p q f : Ω → ℝ)
    (hp : ∀ x ∈ T, 0 ≤ p x) (hq : ∀ x ∈ T, 0 ≤ q x)
    (habs : ∀ x ∈ T, q x = 0 → p x = 0)
    (hpsum : ∑ x ∈ T, p x = 1) (hqsum : ∑ x ∈ T, q x = 1) :
    ((∑ x ∈ T, p x * f x) - ∑ x ∈ T, q x * f x) ^ 2 ≤
      (2 / 3 : ℝ) * (∑ x ∈ T, p x * Real.log (p x / q x)) * (∑ x ∈ T, p x * f x ^ 2) +
      (4 / 3 : ℝ) * (∑ x ∈ T, p x * Real.log (p x / q x)) * (∑ x ∈ T, q x * f x ^ 2) := by
  let A := fun x => (p x - q x) ^ 2 / (p x + 2 * q x)
  let B := fun x => (p x + 2 * q x) * f x ^ 2
  have ha : ∀ x ∈ T, 0 ≤ A x := fun x hx =>
    div_nonneg (sq_nonneg _) (by linarith [hp x hx, hq x hx])
  have hb : ∀ x ∈ T, 0 ≤ B x := fun x hx =>
    mul_nonneg (by linarith [hp x hx, hq x hx]) (sq_nonneg _)
  have hpt : ∀ x ∈ T, ((p x - q x) * f x) ^ 2 ≤ A x * B x := by
    intro x hx
    by_cases hzero : p x + 2 * q x = 0
    · have hp0 : p x = 0 := by linarith [hp x hx, hq x hx]
      have hq0 : q x = 0 := by linarith [hp x hx, hq x hx]
      simp [A, B, hp0, hq0]
    · have he : A x * B x = (p x - q x) ^ 2 * f x ^ 2 := by
        dsimp [A, B]
        rw [← mul_assoc, div_mul_cancel₀ _ hzero]
      rw [he, mul_pow]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T ha hb hpt
  have had : (∑ x ∈ T, A x) ≤
      (2 / 3 : ℝ) * ∑ x ∈ T, p x * Real.log (p x / q x) := by
    calc (∑ x ∈ T, A x) ≤
        ∑ x ∈ T, (2 / 3 : ℝ) * (p x * Real.log (p x / q x) - p x + q x) :=
          Finset.sum_le_sum (fun x hx => sharpKL_mass_bound (hp x hx) (hq x hx) (habs x hx))
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpsum, hqsum]
        ring
  have hbe : (∑ x ∈ T, B x) =
      (∑ x ∈ T, p x * f x ^ 2) + 2 * ∑ x ∈ T, q x * f x ^ 2 := by
    dsimp [B]
    simp_rw [add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiff : (∑ x ∈ T, p x * f x) - ∑ x ∈ T, q x * f x =
      ∑ x ∈ T, (p x - q x) * f x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => (sub_mul _ _ _).symm)
  rw [hdiff]
  calc (∑ x ∈ T, (p x - q x) * f x) ^ 2 ≤ (∑ x ∈ T, A x) * ∑ x ∈ T, B x := hcs
    _ ≤ ((2 / 3 : ℝ) * ∑ x ∈ T, p x * Real.log (p x / q x)) * ∑ x ∈ T, B x :=
      mul_le_mul_of_nonneg_right had (Finset.sum_nonneg hb)
    _ = _ := by rw [hbe]; ring

open MeasureTheory

/-- Integral form for the actual finitely supported probability laws. -/
theorem sharpKL_integral_cauchySchwarz {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (p q : PMF Ω) (hq : q.support.Finite)
    (hpq : p.support ⊆ q.support) (f : Ω → ℝ) :
    ((∫ x, f x ∂p.toMeasure) - ∫ x, f x ∂q.toMeasure) ^ 2 ≤
      (2 / 3 : ℝ) * finiteRelativeEntropy p q * (∫ x, f x ^ 2 ∂p.toMeasure) +
      (4 / 3 : ℝ) * finiteRelativeEntropy p q * (∫ x, f x ^ 2 ∂q.toMeasure) := by
  have hp : p.support ⊆ (hq.toFinset : Set Ω) := by simpa using hpq
  have hq' : q.support ⊆ (hq.toFinset : Set Ω) := by simp
  have habs : ∀ x ∈ hq.toFinset, (q x).toReal = 0 → (p x).toReal = 0 := by
    intro x _ hx
    have hqtop : q x ≠ ⊤ := ne_of_lt ((PMF.coe_le_one q x).trans_lt ENNReal.one_lt_top)
    have hq0 : q x = 0 := ((ENNReal.toReal_eq_zero_iff (q x)).mp hx).resolve_right hqtop
    have hp0 : p x = 0 := by
      by_contra h
      exact (PMF.mem_support_iff q x).mp (hpq ((PMF.mem_support_iff p x).mpr h)) hq0
    simp [hp0]
  have h := sharpKL_finite_cauchySchwarz hq.toFinset (fun x => (p x).toReal)
    (fun x => (q x).toReal) f (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => ENNReal.toReal_nonneg) habs
    (PMF.sum_toReal_eq_one_of_support_subset p _ hp)
    (PMF.sum_toReal_eq_one_of_support_subset q _ hq')
  rw [PMF.integral_eq_sum_of_support_subset hp f, PMF.integral_eq_sum_of_support_subset hq' f,
    PMF.integral_eq_sum_of_support_subset hp (fun x => f x ^ 2),
    PMF.integral_eq_sum_of_support_subset hq' (fun x => f x ^ 2),
    finiteRelativeEntropy_eq_sum p q _ hp]
  simpa only [smul_eq_mul] using h

end Vtlean.Finitary
