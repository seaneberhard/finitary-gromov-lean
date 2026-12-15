import Vtlean.NonVN.WordBall

/-!
# The pointwise logarithmic endgame
Calibration of the two radii and the degree for the December proof.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {b R x y : ℝ} {S : Finset G}

def ell (x : ℝ) := log (exp 1 + x)

theorem one_le_ell (hx : 0 ≤ x) : 1 ≤ ell x :=
  (Real.le_log_iff_exp_le (by positivity : 0 < exp 1 + x)).mpr (le_add_of_nonneg_right hx)

theorem ell_pos (hx : 0 ≤ x) : 0 < ell x := one_pos.trans_le (one_le_ell hx)

theorem ell_mono (hx : 0 ≤ x) (hxy : x ≤ y) : ell x ≤ ell y :=
  Real.log_le_log (by positivity) (by gcongr)

theorem growthTerm_mono (h : x ≤ y) : growthTerm x R ≤ growthTerm y R :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    (by positivity)

theorem term_le_square (hR : 1 ≤ R) (hb : 0 ≤ b) : growthTerm b R ≤ b * log R ^ 2 := by
  have hd : 1 ≤ ell (log R) ^ 4 := one_le_pow₀ (one_le_ell (Real.log_nonneg hR))
  exact div_le_self (by positivity) hd

theorem growth_at_one (b : ℝ) (S : Finset G) :
    growthTerm b 1 ≤ log ((ball S 1).card : ℝ) := by
  have h : (1 : ℝ) ≤ (ball S 1).card := by
    exact_mod_cast (show 1 ≤ (ball S 1).card from Finset.card_pos.mpr ⟨1, one_ball S _⟩)
  simpa [growthTerm] using Real.log_nonneg h

/-- Logarithmic degree at the *given* radius. -/
def degree (S : Finset G) (R : ℝ) : ℝ := log ((ball S R).card : ℝ) / log R

theorem degree_mul (S : Finset G) (hR : 1 < R) :
    degree S R * log R = log ((ball S R).card : ℝ) :=
  div_mul_cancel₀ _ (Real.log_pos hR).ne'

theorem degree_ge_one (hS : Subgroup.closure (S : Set G) = ⊤)
    (hne : ¬ ∀ x, x ∈ ball S R) (hR : 1 < R) : 1 ≤ degree S R := by
  have hpos := Real.log_pos hR
  apply (le_div_iff₀ hpos).mpr
  rw [one_mul]
  exact Real.log_le_log (by linarith) (radius_lt_card hS hne (by linarith)).le

theorem volume_eq_rpow (S : Finset G) (hR : 1 < R) :
    ((ball S R).card : ℝ) = R ^ degree S R := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < R), mul_comm, degree_mul S hR,
    Real.exp_log (card_pos S _)]

/-- Direct failure inequality (equation direct-failure).
No optimization in a fixed exponent-loss parameter occurs. -/
theorem degree_lt (hR : 1 < R)
    (hsmall : log ((ball S R).card : ℝ) < growthTerm b R) :
    degree S R < b * log R / (ell (log R)) ^ 4 := by
  apply (div_lt_iff₀ (Real.log_pos hR)).mpr
  rw [show b * log R / ell (log R) ^ 4 * log R = growthTerm b R by unfold ell growthTerm; ring]
  exact hsmall

theorem direct_failure (hR : 1 < R) (hb : 0 ≤ b)
    (hsmall : log ((ball S R).card : ℝ) < growthTerm b R) :
    degree S R < b * log R := by
  apply (degree_lt hR hsmall).trans_le
  exact div_le_self (mul_nonneg hb (Real.log_nonneg hR.le))
    (one_le_pow₀ (one_le_ell (Real.log_nonneg hR.le)))

/-- The short representatives use radius R^(1/10). -/
def short (R : ℝ) : ℝ := R ^ (1 / 10 : ℝ)

/-- One radius for every cyclic extension. -/
def common (R : ℝ) : ℝ := R ^ (1 / 2 : ℝ)

theorem log_short (hR : 1 ≤ R) : log (short R) = log R / 10 := by
  rw [short, Real.log_rpow (by linarith : 0 < R)]
  ring

theorem log_common (hR : 1 ≤ R) : log (common R) = log R / 2 := by
  rw [common, Real.log_rpow (by linarith : 0 < R)]
  ring

theorem one_lt_short (hR : 1 < R) : 1 < short R :=
  Real.one_lt_rpow hR (by norm_num)

theorem short_le (hR : 1 ≤ R) : short R ≤ R :=
  Real.rpow_le_self_of_one_le hR (by norm_num)

theorem one_le_common (hR : 1 ≤ R) : 1 ≤ common R :=
  Real.one_le_rpow hR (by norm_num)

/-- Passage to the tenth power scale with exactly a factor 100. -/
theorem tenth_term (hR : 1 < R) (hb : 0 ≤ b) :
    growthTerm (b / 100) R ≤ growthTerm b (short R) := by
  have hL := Real.log_nonneg hR.le
  have hL' := Real.log_nonneg (one_lt_short hR).le
  have he := ell_mono hL' (Real.log_le_log (zero_lt_one.trans (one_lt_short hR)) (short_le hR.le))
  have he' := ell_pos hL'
  change b / 100 * log R ^ 2 / ell (log R) ^ 4 ≤
    b * log (short R) ^ 2 / ell (log (short R)) ^ 4
  rw [show b / 100 * log R ^ 2 = b * log (short R) ^ 2 by rw [log_short hR.le]; ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ he'.le he 4)

theorem tenth_failure (hR : 1 < R) (hb : 0 ≤ b)
    (hsmall : log ((ball S R).card : ℝ) < growthTerm (b / 100) R) :
    log ((ball S (short R)).card : ℝ) < growthTerm b (short R) := by
  refine lt_of_le_of_lt (Real.log_le_log (card_pos _ _) ?_) (hsmall.trans_le (tenth_term hR hb))
  exact Nat.cast_le.mpr <| Finset.card_le_card (ball_mono (short_le hR.le))

end Vtlean.NonVN
