/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedDesign
public import PowerGap.BiasLoss

/-! A real lower bound for the first trace survives to the third power in the mixed product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 25000000
variable {t i h q n : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

variable {U₀ : Rot E}

omit [DecidableEq (Rot E)] in
theorem real_product (v : bias J V ≤ 1/100) (a : SquaresBias L ε J V U)
    (e : ‖ctau J (op W) - ctau J (op U) * ctau J (op V)‖ ≤ ε) :
    (bias J V)^2 * tau (op V) - 2*ε ≤ tau (op W) := by
  let c : ℂ := (↑((bias J V)^2:ℝ))
  have x : ‖(ctau J (op U) - c)*ctau J (op V)‖ ≤ ε := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v.trans (by norm_num))).trans a.first
  have z := (norm_sub_le_norm_sub_add_norm_sub (ctau J (op W)) (ctau J (op U)*ctau J (op V))
      (c*ctau J (op V)))
  rw [← sub_mul] at z
  have p := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (z.trans (add_le_add e x)))
  unfold c at p
  rw [Complex.sub_re,Complex.re_ofReal_mul,ctau_re,ctau_re] at p
  linarith only [p]

omit [DecidableEq (Rot E)] in
theorem real_third (big : 6000001 ≤ t) {i j k : ℕ}
    (v : invPower t i ≤ tau (op V)) (b : bias J V ≤ 1/100)
    (a : SquaresBias L (2*invPower t k) J V U)
    (e : ‖ctau J (op W) - ctau J (op U) * ctau J (op V)‖ ≤ 2*invPower t k)
    (p : i+i+i < j) (z : j ≤ k) : invPower t j ≤ tau (op W) := by
  have l := invPower_gain big p (by norm_num : (5:ℝ) ≤ 6000001)
  rw [← invPower_mul,← invPower_mul,← sq] at l
  have q := mul_le_mul (pow_le_pow_left₀ (invPower_pos big _).le (v.trans (real_le_bias J _)) 2)
    v (invPower_pos big _).le (sq_nonneg _)
  linarith only [q,real_product b a e,l,invPower_mono big z]

end Sketch
end BGT.Gap.Power.Rotations
