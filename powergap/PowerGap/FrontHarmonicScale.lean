/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontHarmonicRank

/-! The square-root loss from the extra rank is at most one over t^11200000. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


theorem FieldData.mass_scale (z : FieldData t p s B J K η) :
    √(power t 31500000) ≤ (power t 11200000)⁻¹*√(finrank ℝ E:ℝ) ∧
    √(finrank ℝ E:ℝ)*((testScale t)^3)⁻¹ ≤ (power t 11200000)⁻¹ ∧
    (power t 11200000)⁻¹ ≤ 1/8 := by
  have t₀ := z.big
  have high : 6000001 ≤ t := by omega
  have a : 8 ≤ power t 11200000 := by
    unfold power
    exact_mod_cast (by omega : 8 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have b : 0 < power t 11200000 := by linarith
  have h : power t 53999000 ≤ (finrank ℝ E:ℝ) := Nat.cast_le.mpr z.high.le
  have d := (power_mono high (by decide : 11200000 ≤ (53999000:ℕ))).trans h
  obtain ⟨m,dim,_⟩ := z.test_room
  have s : 1 ≤ testScale t := by linarith
  refine ⟨?_,?_,by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) a⟩
  · rw [le_inv_mul_iff₀ b]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (power_pos high _).le,sq,power_mul,power_mul]
    exact (power_mono high (by decide : 53900000 ≤ (53999000:ℕ))).trans h
  · have k := Real.sqrt_le_iff.mpr
      ⟨le_trans zero_le_one s,dim.trans (le_self_pow₀ s (by decide))⟩
    refine (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ ((testScale t)^3)⁻¹)).trans ?_
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) b,one_mul]
    exact (mul_le_mul_of_nonneg_left (d.trans dim) (by positivity)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ s (by decide)))


end Front
end BGT.Gap.Power.Rotations
