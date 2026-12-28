/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingEnv

/-! Operator norm error margins for the two transfers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
variable {p e z f : ℝ}

theorem track_margin (big : 4 ≤ p) (lim : z ≤ p^6) :
    z*(2*(2*(p^24)⁻¹)) ≤ (p^8)⁻¹ := by
  have pos : 0 < p := by linarith
  have v : 4 ≤ p^10 := big.trans (le_self_pow₀ (by linarith) (by decide))
  calc
    _ ≤ p^6*(2*(2*(p^24)⁻¹)) := mul_le_mul_of_nonneg_right lim (by positivity)
    _ = p^6*(4*(p^24)⁻¹) := by ring
    _ ≤ p^6*(p^10*(p^24)⁻¹) := by gcongr
    _ = (p^8)⁻¹ := by field_simp

theorem slack_margin (big : 4 ≤ p) : 4*(p^8)⁻¹ ≤ (p^4)⁻¹ := by
  have pos : 0 < p := by linarith
  have v : 4 ≤ p^4 := big.trans (le_self_pow₀ (by linarith) (by decide))
  exact (mul_le_mul_of_nonneg_right v (show 0 ≤ (p^8)⁻¹ by positivity)).trans_eq
    (show p^4*(p^8)⁻¹=(p^4)⁻¹ by field_simp)

theorem model_margin (big : 4 ≤ p) (lim : z ≤ p^6) (wide : p^8 ≤ e)
    (pos : 0 < f) (short : f ≤ p) :
    z*(2*(2*(p^24)⁻¹))+(e^100)⁻¹ ≤ f⁻¹ := by
  have pp : 1 ≤ p := by linarith
  have h := track_margin big lim
  have w : 1 ≤ e := (one_le_pow₀ pp).trans wide
  have a : (e^100)⁻¹ ≤ (p^8)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (wide.trans (le_self_pow₀ w (by decide)))
  have c := slack_margin big
  have d : (p^4)⁻¹ ≤ f⁻¹ :=
    (inv_le_inv₀ (by positivity) pos).mpr (short.trans (le_self_pow₀ pp (by decide)))
  have v : 0 ≤ (p^8)⁻¹ := by positivity
  linarith only [h,a,c,d,v]

theorem cells_margin (big : 4 ≤ p) (lim : z ≤ p^6)
    (pos : 0 < f) (cost : p^8 ≤ f) :
    2*f⁻¹+2*(z*(2*(2*(p^24)⁻¹))) ≤ (p^4)⁻¹ := by
  have h := track_margin big lim
  have a := (inv_le_inv₀ pos (by positivity)).mpr cost
  linarith only [h,a,slack_margin big]

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
