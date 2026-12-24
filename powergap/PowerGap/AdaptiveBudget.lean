/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapConflict

/-! A uniform polynomial length allowance for enlarging the small initial deficit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

def arcSteps (t : ℕ) := 150*(Nat.log 2 t+1)*1500000

theorem enough_arc (big : 6000001 ≤ t) :
    1 ≤ (1+(1:ℝ)/200)^(arcSteps t)*invPower t 1500000 := by
  rw [invPower,← div_eq_mul_inv,one_le_div (power_pos big _),arcSteps,pow_mul,pow_mul]
  have h : (2:ℝ) ≤ (1+1/200)^150 := by
    have r : (1:ℝ)+25*(1/200) ≤ (1+1/200)^25 := by norm_num
    rw [show 150=25*6 by decide,pow_mul]
    exact le_trans (by norm_num : (2:ℝ) ≤ (1+25*(1/200))^6)
      (pow_le_pow_left₀ (by norm_num) r _)
  have g : (t:ℝ) ≤ 2^(Nat.log 2 t+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  rw [power,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (g.trans (pow_le_pow_left₀ (by norm_num) h _)) _

theorem arc_steps_length (big : 6000001 ≤ t) : 2^arcSteps t ≤ t^450000000 := by
  have r : 2^(Nat.log 2 t+1) ≤ t^2 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) (by omega)
  rw [arcSteps,Nat.mul_comm 150,pow_mul,pow_mul,show 450000000 = 2*150*1500000 by decide,
    pow_mul t,pow_mul t]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left r _) _

theorem initial_deficit (big : 6000001 ≤ t) (e : ℕ) :
    invPower t (e-((Rotations.splitAt e)+10)) ≤ arcThreshold t e ^ 2 := by
  rw [arcThreshold,sq,invPower_mul]
  exact invPower_mono big (by omega)

theorem adaptive_gain (big : 6000001 ≤ t) (lo : 1512395 ≤ e)
    (h : invPower t (e-((Rotations.splitAt e)+10)) ≤ 1-r) (b : 1/100 ≤ r)
    (v : s ≤ r^2 + 2*invPower t (e-((Rotations.splitAt e)+3))) :
    (1+1/200)*(1-r) ≤ 1-s := by
  have d := invPower_gain big (by clear * - lo; rw [Rotations.splitAt_eq]; omega : e-((Rotations.splitAt e)+10) < e-((Rotations.splitAt e)+3)) (by norm_num : (400:ℝ) ≤ 6000001)
  have p := (invPower_pos big _).le.trans h
  linarith only [h,v,d,mul_le_mul_of_nonneg_right b p]

end Sketch
end BGT.Gap.Power.Rotations
