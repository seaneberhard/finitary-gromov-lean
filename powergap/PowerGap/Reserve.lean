/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! A square-root reserve for repeated quotienting. The variable H is the log
of the absolute volume. The growth condition uses a separate relative volume. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {D D' : ℕ} {u H H' a b : ℝ}

/-- The loss is truncated, so no bound on the size of the initial marking
is needed. Each quotient drops H by log 2 and costs at most √D / 2 steps. -/
structure Reserve (D : ℕ) (H u : ℝ) : Prop where
  pos : 0 ≤ u
  charge : exp (u/2) + min H (√D/4) ≤ √D

theorem Reserve.fresh (p : 0 ≤ u) (room : 4 * exp u ≤ D) :
    Reserve D H u := by
  have hs : 2 * exp (u/2) ≤ √D := by
    have h := sqrt_le_sqrt room
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4), ← exp_half,
      show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]] at h
    exact h
  exact ⟨p, by linarith [min_le_right H (√D/4), exp_pos (u/2)]⟩

theorem Reserve.bound (h : Reserve D H u) (v : 0 ≤ H) :
    exp u ≤ D := by
  have b : exp (u/2) ≤ √D := by
    have he := le_min v (div_nonneg (sqrt_nonneg (D:ℝ)) (by norm_num : (0:ℝ) ≤ 4))
    linarith [h.charge]
  rw [exp_half] at b
  exact (sqrt_le_sqrt_iff (Nat.cast_nonneg D)).mp b

theorem Reserve.log_le (h : Reserve D H u) (v : 0 ≤ H) :
    u ≤ log D := by
  have b := h.bound v
  exact (le_log_iff_exp_le ((exp_pos _).trans_le b)).mpr b

/-- A quotient costs only radius. No penalty on u is incurred. -/
theorem Reserve.quotient (h : Reserve D H u)
    (cost : (D:ℝ) ≤ D' + √D/2)
    (drop : H' + log 2 ≤ H) (small : H' + 1/2 ≤ √D / 4) :
    Reserve D' H' u := by
  have move : √D ≤ √D' + 1/2 := by
    by_contra! hn
    have neg : 0 < √D - 1/2 - √D' := by linarith
    have pos : 0 < √D + √D' := by linarith [sqrt_nonneg (D':ℝ)]
    nlinarith only [mul_pos neg pos,cost,sq_sqrt (Nat.cast_nonneg D),
      sq_sqrt (Nat.cast_nonneg D'),sqrt_nonneg (D':ℝ)]
  have half : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have pay : H' + 1/2 ≤ min H (√D / 4) := le_min (by linarith) small
  exact ⟨h.pos, by linarith [h.charge,min_le_left H' (√D'/4)]⟩

/-- A floor in the radius can be paid for by a fixed gap in exponents. -/
theorem fresh_room (hb : 0 < b) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, 4 * exp (a * log x) ≤ (⌊x ^ b⌋₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop 8),
    (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop 2)] with x hx hg hx2
  have xp : 0 < x := by linarith
  have cmp : (x : ℝ)^a * 8 ≤ x^b := by
    calc
      _ ≤ x ^ a * x ^ (b-a) := mul_le_mul_of_nonneg_left hg (rpow_pos_of_pos xp _).le
      _ = x^b := by rw [← rpow_add xp,add_sub_cancel]
  rw [mul_comm a, ← rpow_def_of_pos xp]
  change 2 ≤ x ^ b at hx2
  linarith only [cmp,hx2,Nat.lt_floor_add_one (x^b)]

theorem eventually_log_power (a : ℝ) (hb : 0 < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * log x ^ a ≤ x ^ b := by
  have h := (isLittleO_log_rpow_rpow_atTop a hb).const_mul_left C
  filter_upwards [h.bound (show (0:ℝ) < 1 by norm_num), eventually_ge_atTop (0:ℝ)] with x hx hp
  change ‖C * log x ^ a‖ ≤ 1 * ‖x ^ b‖ at hx
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hp b)] at hx
  exact (le_abs_self _).trans hx

end BGT.Gap.Power
