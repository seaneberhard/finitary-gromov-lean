/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSharpCut

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Bounding both rescaling factors directly. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

theorem direct_normalization {d m c : ℝ} {i j : ℕ} (big : 6000001 ≤ t)
    (high : invPower t i < a) (dp : 0 < d) (mn : 0 ≤ m)
    (one : 1 ≤ c) (cost : a*c^2 ≤ 16*d*m)
    (room : i < j) :
    ∃ e : ℝ, 0 < e ∧ e^2*m = 1 ∧ e^2 ≤ d*power t j ∧ (e*c)^2 ≤ d*power t j := by
  have v := (mul_le_mul_of_nonneg_right high.le (sq_nonneg c)).trans cost
  rw [invPower,inv_mul_le_iff₀ (power_pos big _)] at v
  have q : c^2 ≤ d*power t j*m := calc
    _ ≤ power t i*(16*d*m) := v
    _ = d*(16*power t i)*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (power_gain big room (by norm_num)) dp.le) mn
  obtain ⟨e,h,b,l⟩ := normalization (mul_pos dp (power_pos big j))
    ((one_le_pow₀ one (n:=2)).trans q)
  refine ⟨e,h,b,l,?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,b,mul_one]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
