/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRenewClose
public import PowerGap.FrontTwentySeventhRenewCharge
public import PowerGap.FrontTwentySeventhRenewFlat

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The extra gain from the energy of the projected tensor. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {J K : E →L[ℝ] E}
  [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
  {b : OrthonormalBasis D ℝ E} {z : Finset D} {i : I}
  {T : (I → D) → ℝ} {ε β : ℝ}

theorem smaller_cost {d r c j R e : ℝ} (dp : 0 < d) (cn : 0 ≤ c) (jn : 0 ≤ j)
    (en : 0 ≤ e) (cr : c ≤ r) (jr : j ≤ r) (flat : d*e ≤ 400*(r+j))
    (room : 25600*r^2 ≤ d*R) :
    4*((c+j)*d⁻¹)^2*e^2 ≤ (4*((R+j)*d⁻¹)^2)/256 := by
  have rp := jn.trans jr
  have a : 16*((c+j)*e) ≤ R+j := by
    apply le_of_mul_le_mul_left _ dp
    have h := mul_le_mul_of_nonneg_left flat (add_nonneg cn jn)
    have w := mul_le_mul (add_le_add cr jr) (add_le_add le_rfl jr)
      (add_nonneg rp jn) (add_nonneg rp rp)
    linarith only [h,w,room,mul_nonneg dp.le jn]
  have b := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right a
    (by positivity : 0 ≤ d⁻¹)) 2
  linarith only [b]

theorem rank_room {d r b t : ℕ} (big : 6000001 ≤ t) (dim : power t b ≤ (d:ℝ))
    (room : r+r < b+27000000) :
    25600*(power t r)^2 ≤ (d:ℝ)*power t 27000000 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right dim (power_pos big _).le)
  rw [sq,power_mul,power_mul]
  exact power_gain big room (by norm_num)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
