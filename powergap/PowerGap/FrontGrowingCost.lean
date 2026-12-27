/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGrowingPrice

/-! Probe count for the full test, and conversion back to its variance threshold. -/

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

theorem growing_probes (big : 120000000 ≤ t) (ord : j ≤ t^13350000) :
    4*j ≤ t^13700000 ∧ j*t^13700000 ≤ t^27187000 ∧
    j+1 ≤ t^13350001 := by
  have tp : 0 < t := by omega
  refine ⟨?_,?_,?_⟩
  · refine (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right tp (by decide)
  · refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)

  · rw [show (13350001:ℕ)=13350000+1 by decide,pow_succ']
    have v : 0 < t^13350000 := by positivity
    have m := Nat.mul_le_mul_right (t^13350000) (by omega : 2 ≤ t)
    omega

theorem growing_rate (big : 120000000 ≤ t) :
    0 ≤ 2/power t 13700000 ∧ 2/power t 13700000 ≤ invPower t 13600000 ∧
    10000000*invPower t 1500 ≤ invPower t 517 := by
  have h : 6000001 ≤ t := by omega
  have v := power_pos h 13700000
  refine ⟨by positivity,?_,?_⟩
  · rw [div_eq_mul_inv]
    exact invPower_gain h (by decide) (by norm_num)
  · have w : 10000000 ≤ (t:ℝ) := by exact_mod_cast (by omega : 10000000 ≤ t)
    have e : 10000000 ≤ power t 1 := by simpa [power] using w
    exact (mul_le_mul_of_nonneg_right e (invPower_pos h _).le).trans
      (power_inv_bound h (by decide))

end Front
end BGT.Gap.Power.Rotations
