/- Growth project. Geometric gain without a fixed loss in the exponent.
   Apache-2.0. -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace Growth.Adaptive
variable {x y ε a l : ℝ} {t g : ℕ}

/-- Each step in the forecast uses the current score, the remaining
variance, and an error proportional to the score. -/
theorem gain (p : 0 ≤ x) (nn : 0 ≤ ε) (lo : 0 ≤ a) (hi : a ≤ 1)
    (room : 19*ε ≤ a*x*(1-x)) (step : 2*x*(1+x)-19*ε < (1+x)^2*y) :
    (2-a)*x < (1+(1-a)*x)*y := by
  by_contra! bad
  have yp : 0 < 1+(1-a)*x := by
    have u := mul_nonneg (sub_nonneg.mpr hi) p
    linarith only [u]
  have q := mul_le_mul_of_nonneg_left bad (sq_nonneg (1+x))
  have r := mul_lt_mul_of_pos_left step yp
  have w := mul_le_mul_of_nonneg_right room (show 0 ≤ 1+x by linarith only [p])
  linarith only [q,r,w,mul_nonneg (mul_nonneg lo p) nn]

theorem advance (p : 0 ≤ x) (k : x < 1) (topy : y ≤ 1) (nn : 0 ≤ ε)
    (lo : 0 ≤ a) (hi : a ≤ 1) (room : 19*ε ≤ a*x*(1-x))
    (step : 2*x*(1+x)-19*ε < (1+x)^2*y) (o : l*(1-x) ≤ x) :
    x ≤ y ∧ (2-a)*l*(1-y) ≤ y := by
  have h := gain p nn lo hi room step
  have b := mul_nonneg (sub_nonneg.mpr hi) p
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 1+(1-a)*x by linarith only [b])
    linarith only [h,mul_nonneg b (sub_nonneg.mpr k.le)]
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr k)
    have m := mul_le_mul_of_nonneg_right o (sub_nonneg.mpr topy)
    linarith only [h,mul_le_mul_of_nonneg_left m (show 0 ≤ 2-a by linarith only [hi])]

def loss (t : ℕ) : ℝ := ((t:ℝ)^2)⁻¹
def rounds (t g : ℕ) := Nat.log 2 (t^(g+1))+1

theorem fits (big : 2 ≤ t) (large : g+2 ≤ t) :
    rounds t g ≤ t^2 ∧ 2^(rounds t g) ≤ t^(g+2) := by
  have p : 0 < t := by omega
  unfold rounds
  constructor
  · have w : t^(g+1) < 2^(t^2) := by
      refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le _) ?_
      rw [← pow_mul,sq]
      exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left (by omega) p)
    have z := Nat.pow_log_le_self 2 (show t^(g+1) ≠ 0 by positivity)
    have h : Nat.log 2 (t^(g+1)) < t^2 := by
      by_contra! l
      exact (w.not_ge ((Nat.pow_le_pow_right (by decide) l).trans z))
    omega
  rw [pow_succ,pow_succ t (g+1)]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity)) big

theorem low (big : 2 ≤ t) :
    0 ≤ loss t ∧ loss t ≤ 1 ∧ 0 < 2-loss t := by
  have h : (2:ℝ) ≤ t := by exact_mod_cast big
  have c : 1 ≤ (t:ℝ)^2 := by nlinarith
  have m : loss t ≤ 1 := inv_le_one_of_one_le₀ c
  exact ⟨by unfold loss; positivity,m,by linarith⟩

theorem schedule (big : 2 ≤ t) (large : g+2 ≤ t) :
    (t:ℝ)^g < (2-loss t)^rounds t g ∧
    2^(rounds t g) ≤ t^(g+2) := by
  obtain ⟨c,d⟩ := fits big large
  obtain ⟨l,u,_⟩ := low big
  refine ⟨?_,d⟩
  have ht : (2:ℝ) ≤ t := by exact_mod_cast big
  have cr : (rounds t g:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast c
  have z : (rounds t g:ℝ)*loss t ≤ 1 := by
    rw [loss,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr cr
  have b := one_add_mul_le_pow (a:= -(loss t)/2) (by linarith only [u]) (rounds t g)
  have bound : (1:ℝ)/2 ≤ (1 + -(loss t)/2)^rounds t g := by linarith only [z,b]
  have val : (t:ℝ)^(g+1) < 2^rounds t g := by
    unfold rounds
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t^(g+1))
  rw [pow_succ] at val
  rw [show 2-loss t = 2*(1+ -(loss t)/2) by linarith,mul_pow]
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ (t:ℝ)^g by positivity)
  have ww := mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℝ)^rounds t g by positivity)
  linarith only [ww,hh,val]

theorem fee (big : 19 ≤ t) (p : 0 ≤ x) (k : ((t:ℝ)^1000)⁻¹ ≤ 1-x) :
    19*(x*((t:ℝ)^20000)⁻¹) ≤ loss t*x*(1-x) := by
  have b : (19:ℝ) ≤ t := by exact_mod_cast big
  have h : 1 ≤ (t:ℝ) := by linarith
  have q : (19:ℝ)*((t:ℝ)^20000)⁻¹ ≤ ((t:ℝ)^1002)⁻¹ := by
    have a : (19:ℝ)*(t:ℝ)^1002 ≤ (t:ℝ)^20000 := by
      have r := mul_le_mul_of_nonneg_right b (show 0 ≤ (t:ℝ)^1002 by positivity)
      rw [← pow_succ'] at r
      exact r.trans (pow_le_pow_right₀ h (by decide))
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact a
  rw [show 1002=2+1000 by decide,pow_add,mul_inv] at q
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left q p).trans ?_
  unfold loss
  rw [← mul_assoc,mul_comm x]
  exact mul_le_mul_of_nonneg_left k (by positivity)

end Growth.Adaptive
