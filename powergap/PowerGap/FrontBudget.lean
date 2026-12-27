/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReplace

/-! A sufficient precision budget for a common compression. Both the word length and the error are explicit. -/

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

variable {t u a b : ℕ}

theorem fit_length (big : 2 ≤ p) (wide : p^4 ≤ l) (mesh : 8^j ≤ p) (short : k ≤ p) :
    8^j*p*(2*k) ≤ l := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ mesh)
    (Nat.mul_le_mul big short)).trans ?_
  rw [show p*p*(p*p) = p^4 by ring]
  exact wide

theorem fit_error {x : ℝ} (big : 2 ≤ x) (mesh : (8:ℝ)^j ≤ x)
    (d : 0 ≤ δ) (small : δ ≤ (x^110)⁻¹) (cover : η ≤ (x^110)⁻¹) :
    (8:ℝ)^j*x*(4*δ)+η ≤ (x^100)⁻¹ := by
  have p : 0 < x := (by norm_num : (0:ℝ) < 2).trans_le big
  have z : 1 ≤ x^2 := one_le_pow₀ (by linarith only [big])
  have b : 5 ≤ x^8 := le_trans (by norm_num : (5:ℝ) ≤ 2^8)
    (pow_le_pow_left₀ (by norm_num) big _)
  calc
    _ ≤ x*x*(4*(x^110)⁻¹)+(x^110)⁻¹ := by gcongr
    _ = (4*x^2+1)*(x^110)⁻¹ := by ring
    _ ≤ (x^8*x^2)*(x^110)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show 4*x^2+1 ≤ 5*x^2 by linarith only [z]).trans
        (mul_le_mul_of_nonneg_right b (sq_nonneg _))
    _ = (x^100)⁻¹ := by
      rw [← pow_add,show x^110 = x^(8+2)*x^100 by rw [← pow_add],
        mul_inv,mul_inv_cancel_left₀ (by positivity)]

theorem long_precise (big : 2 ≤ p) (wide : p^4 ≤ l) :
    ((l:ℝ)^100)⁻¹ ≤ ((p:ℝ)^110)⁻¹ := by
  have pp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have pos : 0 < p := by omega
  have ll : 0 < l := lt_of_lt_of_le (by positivity) wide
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  refine (pow_le_pow_right₀ pp (by decide : 110 ≤ 4*100)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast wide) _

end Front
end BGT.Gap.Power.Rotations
