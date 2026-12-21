/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.VariableRecords
public import PowerGap.SampleCost

/-! The high mass is squared in the sampling variance. Even a split rank larger than the sample length is affordable. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

theorem small_cost {j d f r w m k m₀ : ℝ} (dp : 0 < d) (fp : 0 ≤ f) (wp : 0 < w)
    (jp : 0 ≤ j) (mp : 0 < m) (kp : 0 < k) (flat : d*f ≤ 10)
    (test : j*(2/m) ≤ 2/w) (sm : j*(2/m) ≤ 1/2)
    (high : k*r^2 ≤ w*d) (low : k*d ≤ w*m₀)
    (tail : k*d ≤ w*w) (ap : 0 < m₀) :
    k*d*(2*((2/m)*(j*((512*(r*f))^2+2*m₀⁻¹))+(2/m)^2*j^2+2*(j*(2/m))^3)) ≤ 10^9 := by
  let x := j*(2/m)
  have xp : 0 ≤ x := by unfold x; positivity
  have scaled : w*x ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ wp).mp test
  have hi : k*d*(x*((512*(r*f))^2)) ≤ 512^2*2*10^2 := by
    apply le_of_mul_le_mul_right _ dp
    calc
      _ = 512^2*(k*r^2)*x*(d*f)^2 := by ring
      _ ≤ 512^2*(w*d)*x*10^2 := by gcongr
      _ = 512^2*(w*x)*10^2*d := by ring
      _ ≤ _ := by gcongr
  have lo : k*d*(x*(2*m₀⁻¹)) ≤ 4 := by
    rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ ap]
    linarith only [mul_le_mul_of_nonneg_right low xp,mul_le_mul_of_nonneg_right scaled ap.le]
  have u : k*d*x^2 ≤ 4 := by
    refine (mul_le_mul_of_nonneg_right tail (sq_nonneg _)).trans ?_
    rw [← sq,← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) scaled 2).trans_eq (by norm_num)
  have v : k*d*(2*x^3) ≤ 4 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) u
    linarith only [mul_le_mul_of_nonneg_right (show x ≤ 1/2 from sm) (sq_nonneg x)]
  unfold x at hi lo u v
  linarith only [hi,lo,u,v]

theorem small_debit {t d j : ℕ} {f : ℝ} (big : 6000001 ≤ t)
    (dim : d ≤ t^3000001) (sz : t^((splitSize t d)+(splitSize t d)+520) ≤ t^1619799*d)
    (ord : j ≤ t^65) (dp : 0 < (d:ℝ)) (fp : 0 ≤ f) (flat : (d:ℝ)*f ≤ 10) :
    2*((2/power t 1619864)*((j:ℝ)*((512*(power t (splitSize t d)*f))^2+2*(power t (pairIndex t d))⁻¹))+
      (2/power t 1619864)^2*(j:ℝ)^2+2*((j:ℝ)*(2/power t 1619864))^3)
      ≤ (power t 3000518)⁻¹ * samplingScale (power t 3000001) d := by
  have test := sample_fit big ord
  have wp := power_pos big 1619799
  have kp := power_pos big 520
  have a : (j:ℝ)*(2/power t 1619864) ≤ 1/2 := by
    refine test.trans ?_
    rw [div_le_div_iff₀ wp (by norm_num)]
    linarith only [power_big big 1619799 (by decide)]
  have high : power t 520*(power t (splitSize t d))^2 ≤ power t 1619799*d := by
    rw [sq,power_mul,mul_comm,power_mul]
    unfold power
    exact_mod_cast sz
  have low (k : ℕ) (h : 3000521 ≤ 1619799+k) : power t 520*(d:ℝ) ≤ power t 1619799*power t k := by
    rw [power_mul]
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dim) kp.le).trans ?_
    change power t 520*power t 3000001 ≤ _
    rw [power_mul]
    exact power_mono big h
  have debit : power t 520*(d:ℝ) ≤ power t 1619799*power t (pairIndex t d) := by
    unfold power
    exact_mod_cast pair_room big dim
  have g := small_cost dp fp wp (Nat.cast_nonneg j) (power_pos big _) kp
    flat test a high debit (low _ (by decide)) (power_pos big _)
  refine le_of_mul_le_mul_left (g.trans ?_) (mul_pos kp dp)
  unfold samplingScale
  have bp := power_pos big 3000518
  rw [mul_left_comm (power t 520*d),← mul_div_assoc,
    mul_right_comm _ (d:ℝ),mul_div_cancel_right₀ _ dp.ne',power_mul,← div_eq_inv_mul,
    le_div_iff₀ bp]
  exact power_gain_two big (by decide) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
