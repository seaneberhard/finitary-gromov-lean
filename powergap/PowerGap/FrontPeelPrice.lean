/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontAngleDual

/-! Polynomial costs of one covariance cut fit inside the factor at index five. -/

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


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


theorem poly_under {n k j : ℕ} (big : 120000000 ≤ t) (bound : n ≤ t^k) (l : k ≤ t^2)
    (large : 3 ≤ j) : (n:ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have v : n ≤ (2:ℕ)^(t^j) := by
    refine bound.trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le k).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ l).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast v

theorem cut_factor {n : ℕ} (big : 120000000 ≤ t) (dim : n ≤ t^58260000) :
    4*(1+8*(n:ℝ)^4) ≤ tower t 5 := by
  let B := tower t 4
  have g : 6000001 ≤ t := by omega
  have d : (n:ℝ) ≤ B := poly_under big dim
    ((by omega : 58260000 ≤ t).trans (Nat.le_self_pow (by decide) t)) (by decide)
  have p : 1 ≤ B := tower_one _ _
  have q : 36 ≤ B := (by norm_num : (36:ℝ) ≤ 80000).trans (tower_big g 4 (by decide))
  have k := pow_le_pow_left₀ (Nat.cast_nonneg _) d 4
  refine le_trans ?_ (tower_raise g (by decide : 4 < 5) (by omega : 5 ≤ t))
  change _ ≤ B^5
  rw [pow_succ' B 4]
  linarith only [k,one_le_pow₀ p (n := 4),mul_le_mul_of_nonneg_right q (show 0 ≤ B^4 by positivity)]

theorem cut_flat [FiniteDimensional ℝ F] {d : ℕ} (X : E ⊗[ℝ] F) (a : √(d:ℝ)*‖mat X‖ ≤ 3/2) :
    (d:ℝ)*‖marginal X‖ ≤ 100 := by
  have u := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),← marginal_norm] at u
  exact u.trans (by norm_num)


end Front
end BGT.Gap.Power.Rotations
