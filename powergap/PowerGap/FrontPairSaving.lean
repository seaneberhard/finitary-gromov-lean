/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairRoom

/-! Comparison of the fourth-moment loss with the spectral threshold. -/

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


variable {t : ℕ}

theorem pair_save (big : 120000000 ≤ t) :
    2*(171*((power t 11200000)⁻¹)^2)^2 +
      2*((power t 31499700)⁻¹ + (power t 31499700)⁻¹) ≤ (power t 31499699)⁻¹ := by
  have b : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have low := power_pos b 31499699
  have p := power_pos b 31499700
  have z : (2*(171:ℝ)^2) * power t 31499700 ≤ (power t 11200000)^4 := by
    have fit : (2*(171:ℝ)^2) ≤ t := by exact_mod_cast (by omega : 2*171^2 ≤ t)
    refine (mul_le_mul_of_nonneg_right fit p.le).trans ?_
    unfold power
    rw [← Nat.cast_mul,← Nat.cast_pow,← pow_mul,← pow_succ']
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right tp (by decide))
  have q : 5*power t 31499699 ≤ power t 31499700 := by
    unfold power
    rw [pow_succ' _ 31499699,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 5 ≤ t)) low.le
  have a : 2*(171*((power t 11200000)⁻¹)^2)^2 ≤ (power t 31499700)⁻¹ := by
    rw [mul_pow,← pow_mul,inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (pow_pos (power_pos b _) _) p,one_mul]
    exact z
  have c : 5*(power t 31499700)⁻¹ ≤ (power t 31499699)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ p low,one_mul]
    exact q
  linarith only [a,c]


end Front
end BGT.Gap.Power.Rotations
