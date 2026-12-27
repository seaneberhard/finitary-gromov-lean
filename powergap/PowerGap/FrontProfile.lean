/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDirect

/-! Parameters for changing the split threshold, the dimension cutoff and the available logarithmic length together. -/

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

variable {Q i : ℕ}

structure Profile (d h w z j r a : ℕ) : Prop where
  index : 17 ≤ j
  size : r < j*3000000
  dim : j*3000000 ≤ d
  top : d ≤ 74000000
  low : 1000 ≤ h
  length : 8 ≤ j*w
  period : j*w+1 ≤ 6000000*5
  room : j*w+3 ≤ h
  reaches : j*w+1 ≤ a+(d-r)
  density : 4500000 < z
  upper : z ≤ 6000000
  count : j*3000000+j*(z-3000000+1)+30 < r+h
  split : a+(d-r)+6 ≤ h
  speed : 3 ≤ a

theorem next_profile :
    Profile 58260000 27188000 1506598 4506600 18 53935000 22852000 := by
  constructor <;> decide

theorem Profile.sizes (g : Profile d h w z j r a) :
    17 ≤ d ∧ r < d ∧ 0 < j ∧ j ≤ d ∧ j*3000000 ≤ d := by
  have i := g.index
  have v := g.size
  have x := g.dim
  omega


end Front
end BGT.Gap.Power.Rotations
