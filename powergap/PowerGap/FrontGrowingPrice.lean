/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGrowingTail

/-! Bounding the terms in the weighted recursion by powers of the parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open CutGram
variable {t d r : ℕ} {β : ℝ}


theorem growing_price (big : 120000000 ≤ t)
    (dim : t^53999000 ≤ d) (ord : j ≤ t^13350001) (rank : r ≤ t^31500000)
    (p : 0 ≤ β) (b : β ≤ invPower t 13600000) :
    Ledger (t^4) β d j r (invPower t 1500) ∧ (j:ℝ)*β ≤ 1 ∧ j ≤ d := by
  have h : 6000001 ≤ t := by omega
  have u : 0 < t := by omega
  have e : (d:ℝ)⁻¹ ≤ invPower t 53999000 :=
    inv_anti₀ (power_pos h _) (Nat.cast_le.mpr dim)
  have c : (j:ℝ) ≤ power t 13350001 := Nat.cast_le.mpr ord
  have g : (r:ℝ)+j ≤ power t 31500001 := by
    have x : (r:ℝ) ≤ power t 31500000 := Nat.cast_le.mpr rank
    have y := c.trans (power_mono h (by decide : 13350001 ≤ 31500000))
    linarith only [x,y,power_gain h (by decide : 31500000 < 31500001)
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have l : (j:ℝ)*β ≤ 1 :=
    (mul_le_mul c b p (power_pos h _).le).trans
      ((power_inv_bound h (by decide : 13350001+1500 ≤ 13600000)).trans (invPower_one h _))
  have dp : 0 < d := (pow_pos u _).trans_le dim
  refine ⟨⟨by exact Nat.one_le_iff_ne_zero.mpr (by positivity),p,by exact_mod_cast dp,
    Nat.cast_nonneg _, (invPower_tiny h (by decide)).trans (by norm_num),?_,?_,?_⟩,l,
      ord.trans ((Nat.pow_le_pow_right u (by decide)).trans dim)⟩
  · refine (mul_le_mul c (pow_le_pow_left₀ p b 2) (sq_nonneg _) (power_pos h _).le).trans ?_
    rw [invPower_pow]
    exact power_inv_bound h (by decide)
  · exact (mul_le_mul l e (by positivity) zero_le_one).trans
      (by rw [one_mul]; exact invPower_mono h (by decide))
  · have y := pow_le_pow_left₀ (by positivity) g 2
    refine (mul_le_mul (mul_le_mul b y (sq_nonneg _) (invPower_pos h _).le) e
      (by positivity) (mul_nonneg (invPower_pos h _).le (sq_nonneg _))).trans ?_
    rw [power_pow,mul_comm (invPower _ _),mul_assoc,invPower_mul]
    exact power_inv_bound h (by decide)

end Front
end BGT.Gap.Power.Rotations
