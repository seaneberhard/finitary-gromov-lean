/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramWeight

/-! One geometric majorant for the accumulated fit error and the entire untested tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

def dust (H : ℕ) (S : Finset I) := (2:ℝ)^S.card*(2^H)⁻¹

omit [Fintype I] [DecidableEq I] in
theorem dust_pos (H : ℕ) (S : Finset I) : 0 ≤ dust H S := by
  unfold dust
  positivity

omit [Fintype I] [DecidableEq I] in
theorem dust_low (S : Finset I) (h : u ≤ ((2:ℝ)^H)⁻¹) : u ≤ dust H S :=
  h.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

omit [Fintype I] [DecidableEq I] in
theorem dust_high (h : H ≤ S.card) : 1 ≤ dust H S := by
  rw [dust,← div_eq_mul_inv,one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) h

omit [DecidableEq I] in
theorem weight_dust (β : ℝ) (H : ℕ) :
    weight β (dust (I := I) H) = (2*β+1)^(Fintype.card I)*((2:ℝ)^H)⁻¹ := by
  classical
  have w := prod_add (fun _ => 2*β) (fun _ => (1:ℝ)) (univ : Finset I)
  have e : (univ : Finset I).powerset = univ := by ext; simp
  simp only [prod_const,card_univ,one_pow,mul_one,e] at w
  simp only [weight,dust,w,sum_mul,← mul_assoc,← mul_pow,mul_comm β 2]

omit [DecidableEq I] in
theorem weight_card (p : 0 ≤ β) (h : ∀ S, 0 ≤ f S) :
    weight β (fun S => ((S.card:ℝ)+1)*f S) ≤ weight (2*β) f := by
  refine sum_le_sum fun S _ => ?_
  have y : (S.card:ℝ)+1 ≤ 2^S.card := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := S.card)))
  rw [mul_pow,mul_left_comm (β^_),mul_assoc]
  exact mul_le_mul_of_nonneg_right y (mul_nonneg (pow_nonneg p _) (h _))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
