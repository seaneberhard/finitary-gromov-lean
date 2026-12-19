/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapSpan
public import PowerGap.JointNet

/-! The excess block dimension finances the more accurate comparison of the two word balls. -/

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

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

def gapCharge (i : ℕ) := 231200-(i+i+i)

theorem gap_price_sum (big : 600001 ≤ t) (d : ℕ) (fit : l+2 ≤ 23000) (lo : t^e ≤ d) (bound : 231580+(l+l) ≤ e+1) :
    d*t^(fineOrder t d) + d*t^((231100-(l+l+l))+5) ≤ d*t^(gapCharge l) := by
  rw [← Nat.mul_add]
  unfold gapCharge
  exact Nat.mul_le_mul_left _ (power_add (by omega) (fine_band big fit lo bound) (by omega))

theorem gap_motion (big : 600001 ≤ t) (j d : ℕ) (fit : l+2 ≤ 23000) :
    power t (powerLength t d)*intermediate t j ≤ invPower t (l+2) := by
  have := powerLength_hi t d
  have a := (inter_step t j).le.trans (dyadic_small _ _)
  rw [invPower,← one_div,le_div_iff₀ (power_pos big _),mul_right_comm,power_mul]
  exact (mul_le_mul_of_nonneg_right
    (polynomial_le_tower big (by omega : (powerLength t d)+(l+2) ≤ 10000000) 4 (by decide))
    (dyadic_pos _ _).le).trans a

theorem Ready.gap_rank (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 23000)
    (b : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J) :
    231580+(l+l) ≤ e+1 := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  refine SafeFamily.gap_rank (Ready.gap_relatives p q) big arc p.units b fit ?_
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

end Sketch
end BGT.Gap.Power.Rotations
