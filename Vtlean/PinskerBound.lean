import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A pointwise real-analysis inequality behind BDCKY's Lemma 17

Benjamini–Duminil-Copin–Kozma–Yadin, *Minimal growth harmonic functions on lamplighter
groups* (Appendix A), bound their `dBTV` quantity by twice the Kullback–Leibler divergence
via the pointwise inequality (their proof of Lemma 17, "expanding around 1"):
`(ξ - 1) ^ 2 / (2 * (1 + ξ)) ≤ ξ * log ξ - ξ + 1` for `ξ > 0`.

We prove this via a two-stage monotonicity argument. Write `φ ξ := 2 * (1 + ξ) *
(ξ * log ξ - ξ + 1) - (ξ - 1) * (ξ - 1)` for (twice) the difference of the two sides; its
derivative is `ψ ξ := 4 * ξ * log ξ + 2 * log ξ - 4 * ξ + 4`. In turn `ψ` has derivative
`4 * log ξ + 2 * ξ⁻¹`, which is strictly positive for `ξ > 0` (as `log y < y / 2` for `y > 0`,
applied at `y = ξ⁻¹`), so `ψ` is strictly increasing; since `ψ 1 = 0`, this gives `ψ ξ ≤ 0` for
`ξ ≤ 1` and `ψ ξ ≥ 0` for `ξ ≥ 1`. Hence `φ` is antitone on `(0, 1]` and monotone on `[1, ∞)`,
and since `φ 1 = 0`, we get `φ ξ ≥ 0` throughout.
-/

namespace Vtlean

open Real

/-- `log y < y / 2` for `y > 0`: since `log y ≤ y / e` (from `log_le_sub_one_of_pos` applied to
`y / e`) and `e > 2`. -/
private lemma log_lt_half_self {y : ℝ} (hy : 0 < y) : Real.log y < y / 2 := by
  have he : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have h1 : Real.log (y / Real.exp 1) ≤ y / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (ne_of_gt hy) (Real.exp_ne_zero 1), Real.log_exp] at h1
  have h2 : Real.log y ≤ y / Real.exp 1 := by linarith
  have h3 : y / Real.exp 1 < y / 2 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [he, hy]
  linarith

private noncomputable def psi (ξ : ℝ) : ℝ := 4 * ξ * Real.log ξ + 2 * Real.log ξ - 4 * ξ + 4

private noncomputable def phi (ξ : ℝ) : ℝ :=
    2 * (1 + ξ) * (ξ * Real.log ξ - ξ + 1) - (ξ - 1) * (ξ - 1)

/-- Bridges a `HasDerivAt` built from combinators (whose function/value may not be *syntactically*
`g`/`c`, only equal to them as real expressions) to the literal target `HasDerivAt g c x`. -/
private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' c x : ℝ} (h : HasDerivAt f f' x)
    (hg : ∀ y, g y = f y) (hc : c = f') : HasDerivAt g c x := by
  rw [hc]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hg)

/-- The derivative of `x ↦ x * log x - x + 1` is `log x` (for `x > 0`). -/
private lemma hasDerivAt_xlogx_sub_add_one {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun x : ℝ => x * Real.log x - x + 1) (Real.log ξ) ξ := by
  have hlog : HasDerivAt Real.log ξ⁻¹ ξ := Real.hasDerivAt_log (ne_of_gt hξ)
  have hmul : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log ξ + ξ * ξ⁻¹) ξ :=
    (hasDerivAt_id ξ).mul hlog
  have hraw := (hmul.sub (hasDerivAt_id ξ)).add_const (1 : ℝ)
  refine hasDerivAt_of_eq hraw (fun y => by simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]; try ring) ?_
  rw [mul_inv_cancel₀ (ne_of_gt hξ)]; ring

private lemma hasDerivAt_psi {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt psi (4 * Real.log ξ + 2 * ξ⁻¹) ξ := by
  have hlog : HasDerivAt Real.log ξ⁻¹ ξ := Real.hasDerivAt_log (ne_of_gt hξ)
  have hxlogx : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log ξ + ξ * ξ⁻¹) ξ :=
    (hasDerivAt_id ξ).mul hlog
  have h4xlogx := hxlogx.const_mul (4 : ℝ)
  have h2log := hlog.const_mul (2 : ℝ)
  have hlin : HasDerivAt (fun x : ℝ => -4 * x + 4) (-4 : ℝ) ξ := by
    have hraw := ((hasDerivAt_id ξ).const_mul (-4 : ℝ)).add_const (4 : ℝ)
    refine hasDerivAt_of_eq hraw (fun y => by simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]; try ring) ?_
    ring
  have hraw := (h4xlogx.add h2log).add hlin
  refine hasDerivAt_of_eq hraw
    (fun y => by simp only [psi, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]; try ring) ?_
  rw [mul_inv_cancel₀ (ne_of_gt hξ)]; ring

private lemma psi_one : psi 1 = 0 := by unfold psi; simp

private lemma psi_deriv_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < 4 * Real.log ξ + 2 * ξ⁻¹ := by
  have hy : (0 : ℝ) < ξ⁻¹ := inv_pos.mpr hξ
  have hlt := log_lt_half_self hy
  rw [Real.log_inv] at hlt
  linarith

private lemma psi_strictMono : StrictMonoOn psi (Set.Ioi (0 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (0 : ℝ))
  · exact fun x hx => (hasDerivAt_psi hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_psi hx).hasDerivWithinAt
  · rw [interior_Ioi]
    exact fun x hx => psi_deriv_pos hx

private lemma psi_nonpos_of_le_one {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : psi ξ ≤ 0 := by
  rcases eq_or_lt_of_le hξ1 with heq | hlt
  · rw [heq, psi_one]
  · have := psi_strictMono hξ (Set.mem_Ioi.mpr (by norm_num)) hlt
    rw [psi_one] at this; linarith

private lemma psi_nonneg_of_one_le {ξ : ℝ} (hξ1 : 1 ≤ ξ) : 0 ≤ psi ξ := by
  rcases eq_or_lt_of_le hξ1 with heq | hlt
  · rw [← heq, psi_one]
  · have hξ : (0 : ℝ) < ξ := lt_trans one_pos hlt
    have := psi_strictMono (Set.mem_Ioi.mpr (by norm_num)) hξ hlt
    rw [psi_one] at this; linarith

private lemma hasDerivAt_phi {ξ : ℝ} (hξ : 0 < ξ) : HasDerivAt phi (psi ξ) ξ := by
  have hB := hasDerivAt_xlogx_sub_add_one hξ
  have hA : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 ξ := by
    have hraw := ((hasDerivAt_id ξ).const_add (1 : ℝ)).const_mul (2 : ℝ)
    refine hasDerivAt_of_eq hraw (fun y => by simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]; try ring) ?_
    ring
  have hsq : HasDerivAt (fun x : ℝ => (x - 1) * (x - 1)) (2 * (ξ - 1)) ξ := by
    have h1 : HasDerivAt (fun x : ℝ => x - 1) (1 : ℝ) ξ := (hasDerivAt_id ξ).sub_const 1
    have hraw := h1.mul h1
    refine hasDerivAt_of_eq hraw (fun y => by simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]; try ring) ?_
    ring
  have hraw := (hA.mul hB).sub hsq
  refine hasDerivAt_of_eq hraw
    (fun y => by simp only [phi, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]; try ring) ?_
  unfold psi; ring

private lemma phi_one : phi 1 = 0 := by unfold phi; simp

private lemma phi_antitoneOn : AntitoneOn phi (Set.Ioc (0 : ℝ) 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (0 : ℝ) 1)
  · exact fun x hx => (hasDerivAt_phi hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun x hx => (hasDerivAt_phi hx.1).hasDerivWithinAt
  · rw [interior_Ioc]
    exact fun x hx => psi_nonpos_of_le_one hx.1 hx.2.le

private lemma phi_monotoneOn : MonotoneOn phi (Set.Ici (1 : ℝ)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
  · exact fun x hx => (hasDerivAt_phi (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun x hx => (hasDerivAt_phi (lt_trans one_pos hx)).hasDerivWithinAt
  · rw [interior_Ici]
    exact fun x hx => psi_nonneg_of_one_le hx.le

private lemma phi_nonneg {ξ : ℝ} (hξ : 0 < ξ) : 0 ≤ phi ξ := by
  by_cases hle : ξ ≤ 1
  · have := phi_antitoneOn ⟨hξ, hle⟩ (Set.mem_Ioc.mpr ⟨one_pos, le_refl 1⟩) hle
    rw [phi_one] at this; linarith
  · have hgt : (1 : ℝ) ≤ ξ := le_of_lt (not_le.mp hle)
    have := phi_monotoneOn (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr hgt) hgt
    rw [phi_one] at this; linarith

/-- **BDCKY's pointwise inequality** (proof of Lemma 17, "expanding around 1"): for `ξ > 0`,
`(ξ - 1) ^ 2 / (2 * (1 + ξ)) ≤ ξ * log ξ - ξ + 1`. -/
theorem sq_div_two_mul_add_one_le_mul_log_sub_add_one {ξ : ℝ} (hξ : 0 < ξ) :
    (ξ - 1) ^ 2 / (2 * (1 + ξ)) ≤ ξ * Real.log ξ - ξ + 1 := by
  have hpos : (0 : ℝ) < 2 * (1 + ξ) := by linarith
  rw [div_le_iff₀ hpos]
  have := phi_nonneg hξ
  unfold phi at this
  nlinarith [this]

end Vtlean
