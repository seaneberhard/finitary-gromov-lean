import Vtlean.NonVN.Times

/-!
# Uniform analytic parameter bounds

All thresholds are absolute. The constant precedes the group, the
marking and the radius, as required in the final theorem.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C x V : ℝ} {k : ℕ}

/-- The common large-parameter hypotheses from the evaluation packing
proposition. We use a generous explicit lower bound for the constant. -/
structure Regime (C x V : ℝ) (k : ℕ) : Prop where
  large : exp 1200000 ≤ C
  xpos : 0 < x
  cost : x ≤ V
  k_one : 1 ≤ (k:ℝ)
  k_log : log (C*(V/x)) ≤ k
  factor_min : (C*(2+V))^100 ≤ factor x k

namespace Regime
variable (h : Regime C x V k)
include h

theorem vpos : 0 < V := h.xpos.trans_le h.cost
theorem c_big : 1200001 ≤ C := by linarith [Real.add_one_le_exp 1200000,h.large]
theorem cpos : 0 < C := (exp_pos _).trans_le h.large
theorem base : C ≤ C*(2+V) := by nlinarith [h.vpos,h.cpos]
theorem base_big : 1200001 ≤ C*(2+V) := h.c_big.trans h.base
theorem base1 : 1 ≤ C*(2+V) := by linarith [h.base_big]

theorem power (i : ℕ) (hi : i ≤ 100) : (C*(2+V))^i ≤ factor x k :=
  (pow_le_pow_right₀ h.base1 hi).trans h.factor_min

theorem factor_base : C*(2+V) ≤ factor x k :=
  (le_self_pow₀ h.base1 (by norm_num : (100:ℕ) ≠ 0)).trans h.factor_min

theorem factor_big : 1200001 ≤ factor x k := h.base_big.trans h.factor_base

theorem factor_log : 1200000 ≤ log (factor x k) :=
  (Real.le_log_iff_exp_le (exp_pos _)).mpr ((h.large.trans h.base).trans h.factor_base)

theorem x_big : 1200000 ≤ x := by
  have he := h.factor_log
  rw [factor,Real.log_exp] at he
  exact he.trans (div_le_self h.xpos.le (by linarith [h.k_one]))

theorem x1 : 1 ≤ x := by linarith [h.x_big]
theorem v1 : 1 ≤ V := h.x1.trans h.cost
theorem d1 : 1 ≤ V/x := (one_le_div h.xpos).mpr h.cost
theorem d_le : V/x ≤ V := div_le_self h.vpos.le h.x1
theorem v_le : 1000000 * (1+V) ≤ C*(2+V) := by nlinarith [h.c_big,h.vpos]
theorem errors : 8*(1+V) ≤ factor x k :=
  (le_trans (by linarith [h.vpos]) h.v_le).trans h.factor_base

theorem size {r : ℝ} (hr : r ≤ 10*V) : r ≤ factor x k :=
  (le_trans (by linarith [h.vpos]) h.v_le).trans h.factor_base

theorem times (j : Fin k) : Times (scale x j) (factor x k) (exp x) :=
  scale_times _ h.xpos.le (by linarith [h.factor_big])

theorem leak_num {r : ℝ} (hr : r ≤ 10*V) : C*√r*(V/x)^2 ≤ factor x k := by
  have hp := h.vpos
  have hx := h.xpos
  have hc := h.cpos
  have hs : √r ≤ C*(2+V) := (Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [h.v_le,h.base_big]⟩)
  have hd : V/x ≤ C*(2+V) := h.d_le.trans (by linarith [h.v_le])
  calc
    _ ≤ C*(2+V)*(C*(2+V))*(C*(2+V))^2 :=
      mul_le_mul (mul_le_mul h.base hs (sqrt_nonneg _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hd 2) (sq_nonneg _) (by positivity)
    _ = (C*(2+V))^4 := by ring
    _ ≤ _ := h.power _ (by norm_num)

theorem leak_small (j : Fin k) {r L : ℝ} (hr : r ≤ 10*V) (hL : 1/factor x k ≤ L) :
    (scale x j * (C*√r*(V/x)^2/(scale x j * factor x k^4)))^2 ≤ L/64 := by
  have hf := (h.times j).F_pos
  have hρ := (h.times j).pos
  have hv := h.vpos
  have hx := h.xpos
  have hc := h.cpos
  have he : scale x j * (C*√r*(V/x)^2/(scale x j * factor x k^4)) ≤ 1/factor x k := by
    have hh := (h.leak_num hr).trans (le_self_pow₀ (h.times j).F_one (by norm_num : (3:ℕ) ≠ 0))
    field_simp at hh ⊢
    linarith
  apply (pow_le_pow_left₀ (by positivity) he 2).trans
  apply le_trans _ (div_le_div_of_nonneg_right hL (by norm_num : (0:ℝ) ≤ 64))
  field_simp
  linarith [h.factor_big]

end Regime

end Vtlean.NonVN
