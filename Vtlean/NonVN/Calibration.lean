import Vtlean.NonVN.SmallGrowth

/-!
# Choosing the absolute constant and the quotient scale

L is the initial log radius, x the current log radius, and d the initial
degree. The dimension D is chosen by the reduction before w. Taking
log w = T D ell(L)^2 is enough for the quotient and keeps every logarithmic
volume loss affordable. The inequalities below specify all constants.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C c T b L d x D : ℝ} {k : ℕ}

/-- Upper coefficient for the number of candidate radii. -/
def width (C : ℝ) : ℝ := 2*C + 2

def windows (C d : ℝ) : ℕ := ⌈log (2*C*d)⌉₊

/-- We select log(w) directly from the dimension, after choosing the
saving scale. This avoids needing an optimizer for a moving degree. -/
def logW (T L D : ℝ) : ℝ := T * D * (ell L) ^ 2

structure Calibration (C c T b : ℝ) : Prop where
  one : 1 ≤ C
  positive : 0 < c
  large : 400*C ≤ T
  pos : 0 < b
  small : 200*b ≤ 1
  window : 16000*C*b*T*(width C)^2 ≤ 1
  budget : 4000*b*T*(width C)^2 ≤ c
  threshold : C < b*T^2

/-- A concrete choice independent of the group and of its universe. -/
def calibrationScale (C c : ℝ) :=
  max (400*C) (max (32000*C^2*(width C)^2) (8000*C*(width C)^2/c))

theorem calibration_at_scale (hC : 1 ≤ C) (hc : 0 < c) :
    Calibration C c (calibrationScale C c) (2*C/(calibrationScale C c)^2) := by
  let T := calibrationScale C c
  have hT : 400*C ≤ T := le_max_left _ _
  have h1 : 32000*C^2*(width C)^2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 8000*C*(width C)^2 / c ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  change Calibration C c T (2*C/T^2)
  have ht : 0 < T := by linarith
  have hp : 0 < C := by linarith
  rw [div_le_iff₀ hc] at h2
  refine ⟨hC,hc,hT,by positivity,?_,?_,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    nlinarith only [h1]
  · field_simp
    nlinarith only [h2]
  · field_simp
    linarith

theorem calibrate (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ T b : ℝ, Calibration C c T b := ⟨_,_,calibration_at_scale hC hc⟩

theorem Calibration.T_pos (a : Calibration C c T b) : 0 < T := by
  linarith [a.one,a.large]

theorem Calibration.wide (a : Calibration C c T b) (hd : 1 ≤ d) (hdL : d ≤ L)
    (h : k = windows C d) :
    1 ≤ (k : ℝ) ∧ log (2*C*d) ≤ (k : ℝ) ∧ (k : ℝ) ≤ width C * ell L := by
  subst k
  have hC := a.one
  have hp : 0 < C := by linarith
  have hd' : 0 < d := by linarith
  have hL : 0 ≤ L := by linarith
  have hx : 0 < log (2*C*d) := Real.log_pos (by nlinarith)
  have hm : log d ≤ ell L := Real.log_le_log hd' (by linarith [Real.exp_pos 1])
  have hz := Real.log_le_sub_one_of_pos (show 0 < 2*C by positivity)
  have he := one_le_ell hL
  unfold windows width
  refine ⟨?_,Nat.le_ceil _,?_⟩
  · exact_mod_cast (show 1 ≤ ⌈log (2*C*d)⌉₊ from Nat.ceil_pos.mpr hx)
  · refine (Nat.ceil_lt_add_one hx.le).le.trans ?_
    rw [Real.log_mul (by positivity) hd'.ne']
    nlinarith

theorem enough_radius (hd : 1 ≤ d) (hdL : d ≤ L) (hL : 200 ≤ L)
    (hx : L / 2 ≤ x) : 2*(d*L) + 1 ≤ exp x := by
  have h1 : d*L ≤ (2*x)^2 := by nlinarith
  have hx' : 0 ≤ x := by linarith
  have h2 := Real.pow_div_factorial_le_exp x hx' 3
  norm_num [Nat.factorial] at h2
  have h3 := mul_le_mul_of_nonneg_right (show 100 ≤ x by linarith) (sq_nonneg x)
  have h4 : 1 ≤ x^2 := one_le_pow₀ (by linarith)
  nlinarith

theorem Calibration.window_lower (a : Calibration C c T b) (hd : 1 ≤ d) (hdL : d ≤ L)
    (hD : 1 ≤ D) :
    4 * log (C * (2 + d*L)) ≤ logW T L D ∧ 1 ≤ logW T L D := by
  have hp := a.one
  have ht := a.large
  have hL : 0 ≤ L := by linarith
  have he := one_le_ell hL
  have hC : 0 < C := by linarith
  have hV : 0 < 2 + d*L := by nlinarith
  have hexp : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h1 : 2 + d*L ≤ (exp 1 + L)^2 := by nlinarith
  have h2 := Real.log_le_log hV h1
  rw [Real.log_pow] at h2
  push_cast at h2
  change log (2 + d*L) ≤ 2*ell L at h2
  have h3 := Real.log_le_sub_one_of_pos hC
  have hmain : 4*(C+2)*ell L ≤ logW T L D := by
    have hcoeff : 4*(C+2) ≤ T*D := by nlinarith
    unfold logW
    exact mul_le_mul hcoeff (by nlinarith) (by linarith) (by nlinarith)
  rw [Real.log_mul hC.ne' hV.ne']
  constructor <;> apply le_trans _ hmain <;> nlinarith

theorem Calibration.core (a : Calibration C c T b) (hd : 1 ≤ d) (hL : 0 ≤ L)
    (hx : L / 2 ≤ x) (hD : 1 ≤ D) (hk : (k : ℝ) ≤ width C * ell L)
    (hf : d * (ell L)^4 ≤ b*L) :
    logW T L D * ((k : ℝ)^2 * d) ≤ 2*b*T*(width C)^2 * D * x := by
  have hd' : 0 ≤ d := by linarith
  have hD' : 0 ≤ D := by linarith
  have ht := a.T_pos
  have hb := a.pos
  have he := ell_pos hL
  calc
    _ ≤ T * D * (ell L)^2 * ((width C * ell L)^2 * d) := by
      unfold logW
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hd') (by positivity)
    _ = T * D * (width C)^2 * (d * (ell L)^4) := by ring
    _ ≤ T * D * (width C)^2 * (b*(2*x)) :=
      mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left (by linarith) hb.le)) (by positivity)
    _ = _ := by ring

theorem Calibration.window_upper (a : Calibration C c T b) (hd : 1 ≤ d) (hL : 0 ≤ L)
    (hx : L / 2 ≤ x) (hD : 1 ≤ D) (hDC : D ≤ 2*C*d)
    (hk1 : 1 ≤ (k : ℝ)) (hk : (k : ℝ) ≤ width C * ell L)
    (hf : d * (ell L)^4 ≤ b*L) :
    logW T L D ≤ x / (4000 * (k : ℝ)) := by
  have hp : 0 < (k : ℝ) := by linarith
  have hd' : 0 < d := by linarith
  have hx' : 0 ≤ x := by linarith
  have hb := a.pos
  have ht := a.T_pos
  apply (le_div_iff₀ (by positivity : 0 < 4000 * (k : ℝ))).mpr
  apply (mul_le_mul_iff_left₀ (mul_pos hp hd')).mp
  calc
    _ = 4000 * (logW T L D * ((k : ℝ)^2*d)) := by ring
    _ ≤ 4000 * (2*b*T*(width C)^2 * D * x) :=
      mul_le_mul_of_nonneg_left (a.core hd hL hx hD hk hf) (by norm_num)
    _ ≤ 4000 * (2*b*T*(width C)^2 * (2*C*d) * x) := by gcongr
    _ = 16000*C*b*T*(width C)^2 * (x*d) := by ring
    _ ≤ (k : ℝ) * (x*d) := mul_le_mul_of_nonneg_right (a.window.trans hk1) (by positivity)
    _ = _ := by ring

theorem Calibration.spend (a : Calibration C c T b) (hd : 1 ≤ d) (hL : 0 ≤ L)
    (hx : L / 2 ≤ x) (hD : 1 ≤ D)
    (hk1 : 1 ≤ (k : ℝ)) (hk : (k : ℝ) ≤ width C * ell L)
    (hf : d * (ell L)^4 ≤ b*L) :
    2 * (k : ℝ) * d * (1000 * logW T L D) ≤ c * D * x / k := by
  have hp : 0 < (k : ℝ) := by linarith
  have hx' : 0 ≤ x := by linarith
  have hD' : 0 ≤ D := by linarith
  apply (le_div_iff₀ hp).mpr
  calc
    _ = 2000 * (logW T L D * ((k : ℝ)^2*d)) := by ring
    _ ≤ 2000 * (2*b*T*(width C)^2 * D * x) :=
      mul_le_mul_of_nonneg_left (a.core hd hL hx hD hk hf) (by norm_num)
    _ = 4000*b*T*(width C)^2 * D * x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a.budget hD') hx'

/-- The square in the quotient estimate and the fourth power in the
denominator cancel exactly. -/
theorem Calibration.quotient_bound (a : Calibration C c T b) (hD : 1 ≤ D)
    (hw : 1 ≤ logW T L D) (hwL : logW T L D ≤ L) :
    C * D^2 < growthTerm b (exp (logW T L D)) := by
  have he := ell_pos (show 0 ≤ logW T L D by linarith)
  have heL := ell_pos (show 0 ≤ L by linarith)
  have hC := a.one
  have hh := ell_mono (show 0 ≤ logW T L D by linarith) hwL
  have hD' : 0 < D := by linarith
  unfold growthTerm
  rw [Real.log_exp]
  change _ < b * logW T L D ^ 2 / ell (logW T L D)^4
  apply (lt_div_iff₀ (by positivity : 0 < ell (logW T L D)^4)).mpr
  calc
    _ ≤ C * D^2 * ell L ^ 4 := by gcongr
    _ = C * (D^2 * ell L ^ 4) := by ring
    _ < b*T^2 * (D^2 * ell L ^ 4) :=
      mul_lt_mul_of_pos_right a.threshold (by positivity)
    _ = _ := by unfold logW; ring

/-- Strict decrease in the natural radius used for simultaneous induction
over all groups and all real radii. -/
theorem smaller_radius {w : ℝ} (hL : 200 ≤ L) (hxL : x ≤ L)
    (hk : 1 ≤ (k : ℝ)) (hw : 1 ≤ w) (hup : w ≤ x / (4000 * (k : ℝ))) :
    ⌊exp w⌋₊ < ⌊exp L⌋₊ := by
  have hmult := (le_div_iff₀ (by linarith : 0 < 4000 * (k : ℝ))).mp hup
  have hnext : w + 1 ≤ L := by nlinarith
  have h : 2*exp w ≤ exp L := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hnext)
    rw [Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  apply (Nat.floor_lt (Real.exp_pos _).le).mpr
  linarith [Nat.lt_floor_add_one (exp L), Real.add_one_le_exp w]

end Vtlean.NonVN
