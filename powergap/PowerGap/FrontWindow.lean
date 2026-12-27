/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBlock
public import PowerGap.LocalLog
public import PowerGap.Spacing
public import PowerGap.StrongStages

/-! The exponents required to fit the simultaneous argument inside the original cover. -/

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

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

structure Window (d h w z : ℕ) : Prop where
  size : 59000000 ≤ d
  top : d ≤ 60000000
  low : 25000000 ≤ h
  hi : h ≤ 26000000
  length : 25000000 ≤ 17*w
  period : 17*w+1 ≤ 5200000*5
  room : 17*w+3 ≤ h
  reaches : 17*w+1 ≤ 17000000+(d-50900000)
  density : 4500000 < z
  count : 100000+17*(z-3000000+1)+30 < h
  split : 17000000+(d-50900000)+6 ≤ h
  trace : d-h < 34000000

theorem previous_window : Window 59755150 25980500 1512398 4512400 := by
  constructor <;> decide

theorem second_window : Window 59678330 25947100 1506598 4506600 := by
  constructor <;> decide

structure Base (t x : ℕ) : Prop where
  big : 120000000 ≤ t
  large : 6000001 ≤ x
  left : x^14900000 ≤ t^5
  right : t^5 ≤ 2^x

theorem base_exists (big : 120000000 ≤ t) (long : 2^(2^64) ≤ t) :
    ∃ x, Base t x := by
  obtain ⟨x,hx,l,r⟩ := choose_local_log
    (long.trans (Nat.le_self_pow (by decide : 5 ≠ (0:ℕ)) t)) le_rfl
  exact ⟨x,big,hx,l,r⟩

end Front
end BGT.Gap.Power.Rotations
