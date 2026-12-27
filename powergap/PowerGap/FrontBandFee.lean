/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandRank

/-! Precision needed for a weakly flat tensor on the three previously projected slots. -/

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


def passTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  testScale t ^ 60 * tightTime t k η i

theorem pass_budget {i : ℕ} (big : 80000 ≤ testScale t)
    (dim : a ≤ testScale t) (p : 0 ≤ a) (q : 0 ≤ tightTime t k η i) :
    a^2 * (((testScale t ^ 4)⁻¹)⁻¹ * passTime t k η i) ≤ wideTime t k η i := by
  have h : 1 ≤ testScale t := by linarith
  rw [inv_inv,passTime,wideTime]
  calc
    _ ≤ testScale t ^ 2 * (testScale t ^ 4 * (testScale t ^ 60 * tightTime t k η i)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p dim _) (by positivity)
    _ = testScale t ^ 66 * tightTime t k η i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by decide)) q

theorem pass_room {d : ℕ} (p : 0 < (d:ℝ)) (room : 4*(8*r) ≤ d)
    (h : a ≤ 3/(d:ℝ)) : (r:ℝ)*a ≤ 1/8 := by
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ p]
  have u : (4:ℝ)*(8*r) ≤ d := by exact_mod_cast room
  linarith only [u,show 0 ≤ (r:ℝ) by positivity]

end Front
end BGT.Gap.Power.Rotations
