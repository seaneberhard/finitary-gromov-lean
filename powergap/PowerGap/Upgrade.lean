/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Exchange

/-! Deductions for the growth exponent, with a common quantitative
criterion for the two classes of groups. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {M K : ℕ} {R α : ℝ}

theorem power_room_real (high : 100 ≤ M) (ha : 1 ≤ α) (le : α ≤ 4)
    (big : 1 ≤ R) (large : 10^6*(M:ℝ) ≤ log R) :
    let v := coefficient M α * (log R)^α
    2 ≤ ⌊tenth R⌋₊ ∧ 50*(⌊2*v⌋₊+1)^3*⌊tenth R⌋₊ ≤ ⌊R⌋₊ := by
  let v := coefficient M α * (log R)^α
  have m : 100 ≤ (M:ℝ) := by exact_mod_cast high
  have lo : 1000 ≤ log R := by linarith only [large,m]
  have pos := zero_lt_one.trans_le big
  have p := zero_lt_one.trans_le (tenth_one big)
  have g : 2 ≤ tenth R := by
    rw [← log_le_log_iff (by norm_num) p,tenth_log big]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨Nat.le_floor (by simpa using g),Nat.le_floor ?_⟩
  have l := log_nonneg big
  have b : log R ≤ 16 * (R ^ (1/16:ℝ)) := by
    have a := log_le_sub_one_of_pos (rpow_pos_of_pos pos (1/16:ℝ))
    rw [log_rpow pos] at a
    linarith
  have vol : v ≤ (1/10^12)*(log R)^4 := by
    have a := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log R) le
    rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,rpow_natCast] at a
    exact mul_le_mul (coefficient_small high ha) a (by positivity) (by positivity)
  have n : (⌊2*v⌋₊:ℝ)+1 ≤ (log R)^4 / 10^7 := by
    have z : 0 ≤ v := mul_nonneg (coefficient_pos high _).le (rpow_nonneg l _)
    have a := Nat.floor_le (by positivity : 0 ≤ 2*v)
    linarith only [a,vol,pow_le_pow_left₀ (by norm_num) lo 4]
  have e : (⌊2*v⌋₊:ℝ)+1 ≤ R^(1/4:ℝ)/10 := by
    have t := pow_le_pow_left₀ l b 4
    rw [mul_pow,← rpow_mul_natCast pos.le,show (1/16:ℝ)*(4:ℕ) = 1/4 by norm_num] at t
    linarith only [t,n,rpow_nonneg pos.le (1/4:ℝ)]
  push_cast
  calc
    _ ≤ 50 * (R^(1/4:ℝ)/10)^3 * tenth R :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 3)
        (by norm_num)) (Nat.floor_le p.le) (by positivity) (by positivity)
    _ = R ^ (17/20:ℝ) / 20 := by
      unfold tenth
      rw [div_pow,← rpow_mul_natCast pos.le,
        show (17/20:ℝ) = (1/4:ℝ)*(3:ℕ)+1/10 by norm_num,rpow_add pos]
      ring
    _ ≤ R := by linarith [rpow_le_self_of_one_le big (by norm_num : (17/20:ℝ) ≤ 1)]

universe u

theorem Sequence.certificate (h : Sequence M K) (high : 100 ≤ M)
    (ha : 1 ≤ α) (le : α ≤ 4)
    (ratio : (10000:ℝ)^α ≤ 10000*K) :
    Certificate.{u} α (coefficient M α) where
  positive := coefficient_pos high α
  series := by
    intro G _ A top R big sz
    have a := (h.common high ha ratio big).series A top
      ((log_le_iff_le_exp (ball_pos A R)).mp sz)
    simpa only [ball,tenth,Nat.floor_natCast] using a
  growth := by
    intro G _ A top nv R big
    apply (lt_log_iff_exp_lt (ball_pos A R)).mpr
    rcases le_total (log R) (10^6*(M:ℝ)) with lo|hi
    · exact ((low_volume high ha big lo).trans (tenth_le big)).trans_lt (ball_linear A top nv)
    obtain ⟨low,room⟩ := power_room_real high ha le big hi
    exact lt_of_not_ge (fun c => nv
      ((h.common high ha ratio big).virtual A top c low room))
  simple := by
    intro G _ _ _ A top na R big endpt
    rcases eq_or_lt_of_le big with eq|lt
    · subst R
      rw [log_one,zero_rpow (by linarith : α ≠ 0),mul_zero]
      exact log_pos ((by norm_num : (1:ℝ) < 2).trans_le (ball_two top le_rfl))
    exact (h.common high ha ratio big).through_diameter A top na lt endpt

theorem MatrixBound.certificate (h : MatrixBound M K) (high : 100 ≤ M)
    (kp : 0 < K) (cap : K ≤ 10000^3) (ha : 1 ≤ α) (le : α ≤ 4)
    (ratio : (10000:ℝ)^α ≤ 10000*K) :
    Certificate.{u} α (coefficient M α) :=
  Sequence.certificate (fun i => h.iterate high kp cap i) high ha le ratio

end BGT.Gap.Power
