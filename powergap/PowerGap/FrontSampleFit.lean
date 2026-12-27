/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSpreadRoom

/-! Three exceptional spaces still leave room for the rotated probes. -/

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


variable {d m h : ℕ}

theorem sample_fit (big : 120000000 ≤ t) (high : t^53999000 < d)
    (a : n ≤ t^53935000) (b : m ≤ t^53935000) (c : h*t^488 ≤ d) :
    (n+m+h)*t^2 ≤ d := by
  have p : 0 < t := by omega
  have l : t^53935000*t^3 ≤ d := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right p (by decide)).trans high.le
  have u := (Nat.mul_le_mul_right _ a).trans l
  have v := (Nat.mul_le_mul_right _ b).trans l
  have w := (Nat.mul_le_mul_left h (Nat.pow_le_pow_right p (by decide : 3 ≤ (488:ℕ)))).trans c
  rw [pow_succ t 2,← mul_assoc] at u v w
  have u' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans u
  have v' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans v
  have w' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans w
  rw [add_mul,add_mul]
  omega

theorem probe_headroom (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    64*(d:ℝ) ≤ tower (t^20) 3 := by
  rw [← Nat.cast_ofNat (n:=64) (R:=ℝ),← Nat.cast_mul]
  refine strong_dim (probe_large big) ?_ _ (by decide)
  rw [← pow_mul]
  exact (Nat.mul_le_mul (show 64 ≤ t by omega) dim).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))

end Front
end BGT.Gap.Power.Rotations
