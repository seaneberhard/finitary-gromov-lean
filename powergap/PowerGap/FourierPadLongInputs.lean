/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadLongBudget

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 960000

set_option exponentiation.threshold 20000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

def longError (t d : ℕ) : ℝ := 10*d*invPower t 357000

theorem LongSizes.error (b : LongSizes d t k h) (big : 6000001 ≤ t) :
    16*longError t d ≤ k := by
  have c : 160*d ≤ k*t^357000 := by
    refine (Nat.mul_le_mul_left 160 b.card.large).trans ?_
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right _ (by omega : 160 ≤ t)).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [longError,invPower,←mul_assoc,mul_inv_le_iff₀ (power_pos big _)]
  rw [←mul_assoc,show (16:ℝ)*10=160 by norm_num]
  unfold power
  exact_mod_cast c

theorem LongSizes.inputs (b : LongSizes d t k h) (base : divisorBase ≤ t)
    (dn : d ≤ 4*n) (nd : n ≤ d) :
    Inputs (n+n) k (t^355000) (t^580000) h (longError t d) ∧ k+1 ≤ n := by
  have big := divisorBase_start.trans base
  have tp : 0 < t := by omega
  have kp : 6000001 ≤ k := big.trans ((Nat.le_self_pow (by decide) _).trans b.low)
  have kn : k+1 ≤ n := by
    have l := (Nat.mul_le_mul_left k (big.trans
      (Nat.le_self_pow (by decide : (351000:ℕ) ≠ 0) _))).trans (b.card.small.trans dn)
    omega
  have p : 0 < invPower t 357000 := invPower_pos big _
  refine ⟨⟨by unfold longError; positivity,by omega,pow_pos tp _,pow_pos tp _,by omega,?_,?_,?_,
    fun _ rp hi => b.divisors base rp hi,b.margin big⟩,kn⟩
  · exact le_trans (by omega : 1024 ≤ k) (Nat.le_mul_of_pos_right k (pow_pos tp _))
  · let w := (t^355000+1)/2
    have a : 32*t^351001 ≤ w := by
      have m : 64*t^351001 ≤ t^355000 := by
        refine (Nat.mul_le_mul_right _ (by omega : 64 ≤ t)).trans ?_
        rw [←pow_succ']
        exact Nat.pow_le_pow_right tp (by decide)
      unfold w
      omega
    have l : (32:ℝ)*n ≤ (k:ℝ)*w := by
      have e := Nat.mul_le_mul_left 32 (nd.trans b.card.large)
      rw [mul_left_comm] at e
      exact_mod_cast e.trans (Nat.mul_le_mul_left k a)
    have m := mul_le_mul_of_nonneg_right (b.error big) (Nat.cast_nonneg (α := ℝ) w)
    change 8*((↑(n+n):ℝ)+w*longError t d) ≤ (k:ℝ)*w
    rw [Nat.cast_add]
    linarith only [l,m]
  · refine b.large.trans ?_
    rw [mul_comm h,←pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by decide))

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
