/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignSum

/-! Range for the probe count, and the three contributions to variance at low order. -/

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


variable {d : ℕ}

theorem few_probes (big : 120000000 ≤ t) (ord : j ≤ t^100000) :
    4*j ≤ t^27080000 ∧ j*t^27080000 ≤ t^27187000 ∧
    (j:ℝ)*(2/power t 27080000) ≤ invPower t 26960000 := by
  have tp : 0 < t := by omega
  refine ⟨?_,?_,?_⟩
  · refine (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right tp (by decide)
  · refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  · rw [div_eq_mul_inv,← mul_assoc,mul_comm (j:ℝ)]
    have o : (j:ℝ) ≤ power t 100000 := Nat.cast_le.mpr ord
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left o (by norm_num : (0:ℝ) ≤ 2))
      (invPower_pos (by omega) 27080000).le).trans
      (power_inv_gain (by omega) (by decide) (by norm_num))

theorem few_budget (big : 120000000 ≤ t) (dim : d ≤ t^58260000)
    (pos : 0 ≤ a) (sm : a ≤ invPower t 26960000) :
    (d:ℝ)*(a*invPower t 31499699+a^2*invPower t 4600000+2*a^3) ≤ invPower t 517 := by
  have h : 6000001 ≤ t := by omega
  have e : (d:ℝ) ≤ power t 58260000 := Nat.cast_le.mpr dim
  have u : (d:ℝ)*(a*invPower t 31499699) ≤ invPower t 518 := by
    refine (mul_le_mul e (mul_le_mul_of_nonneg_right sm (invPower_pos h _).le)
      (mul_nonneg pos (invPower_pos h _).le) (power_pos h _).le).trans ?_
    rw [invPower_mul]
    exact power_inv_bound h (by decide)
  have v : (d:ℝ)*(a^2*invPower t 4600000) ≤ invPower t 518 := by
    refine (mul_le_mul e (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos sm 2)
      (invPower_pos h _).le) (mul_nonneg (sq_nonneg _) (invPower_pos h _).le)
      (power_pos h _).le).trans ?_
    rw [invPower_pow,invPower_mul]
    exact power_inv_bound h (by decide)
  have w : (d:ℝ)*a^3 ≤ invPower t 518 := by
    refine (mul_le_mul e (pow_le_pow_left₀ pos sm 3) (by positivity)
      (power_pos h _).le).trans ?_
    rw [invPower_pow]
    exact power_inv_bound h (by decide)
  linarith only [u,v,w,invPower_gain h (by decide : 517 < 518) (by norm_num : (4:ℝ) ≤ 6000001)]

end Front
end BGT.Gap.Power.Rotations
