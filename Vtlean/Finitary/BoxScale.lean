import Vtlean.Finitary.QuantitativeBox
import Vtlean.Finitary.CutoffScale

/-! # Scalar scales for the operator-norm pigeonhole argument -/

namespace Vtlean.Finitary

/-- The slightly superlinear inverse-power scale absorbs logarithms uniformly in `κ`. -/
theorem box_log_absorption {x κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hscale : 100000 * κ ^ (-1.01 : ℝ) ≤ x) :
    100000 ≤ x ∧ 100000 ≤ κ * x ∧ Real.log x ≤ κ * x / 3 := by
  have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ hκ1
    (by norm_num : (-1.01 : ℝ) ≤ 0)
  have hx : 100000 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have heq : κ * κ ^ (-1.01 : ℝ) = κ ^ (-0.01 : ℝ) := by
    calc κ * κ ^ (-1.01 : ℝ) = κ ^ (1 : ℝ) * κ ^ (-1.01 : ℝ) := by rw [Real.rpow_one]
      _ = κ ^ (-0.01 : ℝ) := by rw [← Real.rpow_add hκ]; norm_num
  have ht := mul_le_mul_of_nonneg_left hscale hκ.le
  have ht' : 100000 * κ ^ (-0.01 : ℝ) ≤ κ * x := by
    calc _ = κ * (100000 * κ ^ (-1.01 : ℝ)) := by rw [← heq]; ring
      _ ≤ _ := ht
  have hp' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ hκ1
    (by norm_num : (-0.01 : ℝ) ≤ 0)
  have htbig : 100000 ≤ κ * x := by linarith
  have hlogt : Real.log (κ * x) ≤ κ * x / 4 := by
    apply (Real.log_le_iff_le_exp (mul_pos hκ hxp)).mpr
    have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ κ * x / 4 by positivity)
    nlinarith [sq_nonneg (κ * x - 32)]
  have hlogκ := Real.log_le_rpow_div (inv_nonneg.mpr hκ.le)
    (by norm_num : (0 : ℝ) < 0.01)
  rw [← Real.rpow_neg_eq_inv_rpow] at hlogκ
  rw [Real.log_inv] at hlogκ
  norm_num at hlogκ ht'
  have hlogmul := Real.log_mul hκ.ne' hxp.ne'
  refine ⟨hx, htbig, ?_⟩
  nlinarith only [ht', hlogκ, hlogt, hlogmul, htbig]

/-- The actual dyadic Milnor depth is bounded by the collision radius. -/
theorem box_depth_le_rpow {R d κ : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hdR : d ≤ Real.log R) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hscale : 100000 * κ ^ (-1.01 : ℝ) ≤ Real.log R) :
    ((dyadicAnnuli R d + 1 : ℕ) : ℝ) ≤ R ^ κ := by
  obtain ⟨hx, ht, hlog⟩ := box_log_absorption hκ hκ1 hscale
  have hRp : 0 < R := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    exact this
  have hquot : d * Real.log R / Real.log 2 ≤ 2 * (Real.log R) ^ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    have := mul_le_mul_of_nonneg_right hdR (show 0 ≤ Real.log R by linarith)
    nlinarith [mul_nonneg (sq_nonneg (Real.log R)) (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ d * Real.log R / Real.log 2 by positivity)
  have hm : ((dyadicAnnuli R d + 1 : ℕ) : ℝ) ≤ 4 * Real.log R ^ 2 := by
    simp only [dyadicAnnuli, Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg (Real.log R - 1)]
  apply hm.trans
  apply Real.le_rpow_of_log_le hRp
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity : Real.log R ^ 2 ≠ 0),
    Real.log_pow]
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  norm_num at ⊢
  nlinarith only [hc, ht, hlog]

/-- The explicit dyadic depth strictly exceeds any polynomial ball-volume upper bound. -/
theorem volume_lt_two_pow_box_depth {n : ℕ} {R d : ℝ} (hR : 0 < R)
    (hvol : (n : ℝ) ≤ R ^ d) : n < 2 ^ (dyadicAnnuli R d + 1) := by
  have hpoly := polynomial_le_dyadic hR d
  have hlt : (n : ℝ) < (2 : ℝ) ^ (dyadicAnnuli R d + 1) := by
    rw [pow_succ]
    have hp : 0 < (2 : ℝ) ^ dyadicAnnuli R d := by positivity
    linarith
  exact_mod_cast hlt

/-- The collision radius satisfies both the Milnor radius budget and the leakage budget. -/
theorem box_radius_and_leakage_budgets {R κ : ℝ} {m : ℕ} (hR : 1 ≤ R)
    (hx : 100000 ≤ Real.log R) (hκ : 0 < κ) (hκmax : κ ≤ 0.01)
    (hm : (m : ℝ) ≤ R ^ κ) :
    (m : ℝ) * ((m : ℝ) + 2 * R ^ κ + 1) ≤ R ∧
      4 * R ^ κ * R ^ (-0.25 : ℝ) ≤ 0.008 := by
  have hRp : 0 < R := by linarith
  have hL : 1 ≤ R ^ κ := Real.one_le_rpow hR hκ.le
  have hhalf : (4 : ℝ) ≤ R ^ (0.5 : ℝ) := by
    rw [Real.rpow_def_of_pos hRp]
    have := Real.add_one_le_exp (Real.log R * 0.5)
    linarith
  have hsq : (R ^ κ) ^ 2 ≤ R ^ (0.5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
    apply Real.rpow_le_rpow_of_exponent_le hR
    norm_num
    linarith
  have h500 : (500 : ℝ) ≤ R ^ (0.24 : ℝ) := by
    rw [Real.rpow_def_of_pos hRp]
    have := Real.add_one_le_exp (Real.log R * 0.24)
    linarith
  have hneg : R ^ (-0.24 : ℝ) ≤ 1 / 500 := by
    rw [Real.rpow_neg hRp.le]
    simpa only [one_div] using (inv_le_inv₀ (by positivity : 0 < R ^ (0.24 : ℝ))
      (by norm_num : (0 : ℝ) < 500)).mpr h500
  constructor
  · calc
      (m : ℝ) * ((m : ℝ) + 2 * R ^ κ + 1) ≤ 4 * (R ^ κ) ^ 2 := by
        have hprod := mul_le_mul hm (show (m : ℝ) + 2 * R ^ κ + 1 ≤ 4 * R ^ κ by linarith)
          (show 0 ≤ (m : ℝ) + 2 * R ^ κ + 1 by positivity) (by positivity : 0 ≤ R ^ κ)
        nlinarith
      _ ≤ R ^ (0.5 : ℝ) * R ^ (0.5 : ℝ) :=
        mul_le_mul hhalf hsq (sq_nonneg _) (by positivity)
      _ = R := by rw [← Real.rpow_add hRp]; norm_num
  · calc
      4 * R ^ κ * R ^ (-0.25 : ℝ) = 4 * R ^ (κ - 0.25) := by
        rw [mul_assoc, ← Real.rpow_add hRp]; rfl
      _ ≤ 4 * R ^ (-0.24 : ℝ) := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
        norm_num
      _ ≤ 0.008 := by linarith

variable {G : Type*} [Group G] [DecidableEq G]

/-- Comparing actual small- and large-ball volumes bounds the growth degree by `log R`. -/
theorem degree_le_log_of_box_volumes (S : Finset G) {R d κ C : ℝ}
    (hR : 1 ≤ R) (hd : 0 < d) (hκ : κ ≤ 1) (hC : 1 ≤ C)
    (hsmall : Real.exp (C * d ^ 2) ≤ ((wordBall S ⌊R ^ κ⌋₊).card : ℝ))
    (hlarge : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d) : d ≤ Real.log R := by
  have hrad : R ^ κ ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR hκ
  have hcard : ((wordBall S ⌊R ^ κ⌋₊).card : ℝ) ≤ (wordBall S ⌊R⌋₊).card := by
    exact_mod_cast Finset.card_le_card (wordBall_mono S (Nat.floor_mono hrad))
  have he := hsmall.trans (hcard.trans hlarge)
  have hlog := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, Real.log_rpow (by linarith : 0 < R)] at hlog
  have hc := mul_le_mul_of_nonneg_right hC (sq_nonneg d)
  nlinarith

end Vtlean.Finitary
