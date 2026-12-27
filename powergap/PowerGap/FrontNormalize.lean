/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontScaleArray

/-! Renormalization after the two contractions, with explicit allowance for the mass lost. -/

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


theorem normalization {m c : ℝ} (p : 0 < c) (h : 1 ≤ c*m) :
    ∃ r : ℝ, 0 < r ∧ r^2*m = 1 ∧ r^2 ≤ c := by
  have mp : 0 < m := pos_of_mul_pos_right (zero_lt_one.trans_le h) p.le
  refine ⟨(Real.sqrt m)⁻¹,by positivity,?_,?_⟩
  · rw [inv_pow,Real.sq_sqrt mp.le,inv_mul_cancel₀ mp.ne']
  rw [inv_pow,Real.sq_sqrt mp.le,← one_div,div_le_iff₀ mp]
  exact h

theorem normalization_cut {d : ℕ} (big : 120000000 ≤ t) (high : t^53999000 < d)
    (m : a^2 ≤ (d:ℝ)*power t 18400000) :
    a^2*(3/(d:ℝ))^2 ≤ invPower t 32000000 := by
  have b : 6000001 ≤ t := by omega
  have e : power t 53999000 ≤ (d:ℝ) := Nat.cast_le.mpr high.le
  have p := (power_pos b _).trans_le e
  refine (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans ?_
  rw [show (d:ℝ)*power t 18400000*(3/(d:ℝ))^2 = 9*power t 18400000*(d:ℝ)⁻¹ by
    field_simp;ring]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (power_pos b _) e)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (power_pos b _).le)).trans
    (power_inv_gain b (by decide) (by norm_num))

theorem normalization_margin (big : 120000000 ≤ t) :
    power t 31500000 * invPower t 32000000 ≤ 1/8 ∧
    invPower t 32000000 ≤ invPower t 31499699 := by
  have b : 6000001 ≤ t := by omega
  exact ⟨(power_inv_bound b (by decide : 31500000+1 ≤ 32000000)).trans
    ((invPower_tiny b le_rfl).trans (by norm_num)),invPower_mono b (by decide)⟩

end Front
end BGT.Gap.Power.Rotations
