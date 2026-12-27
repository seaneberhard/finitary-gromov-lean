/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPilot
public import PowerGap.FrontPrecisions

/-! A valid simultaneous packing grid, including the complete charge for frozen and small coordinates. -/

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

variable {Q : ℕ}

def duration (t w : ℕ) := 2^(t^(17*w+1))

theorem build_grid (prior : Prior Q w z) (g : Window d h w z)
    (b : Base t x) (floor : Q ≤ t) :
    Grid x (t^d) (8*t^(17*w+1)) (t^(d+h-20)) (duration t w)
      (t^(d-50900000)) (t^51000000) (2^(t^(17*w))) (t^17) 3000000
      (z-3000000+1) 1500000 ((2^(t^(17*w)))^2) 16000000
      (((duration t w:ℝ)^12)⁻¹) (((duration t w:ℝ)^4)⁻¹) := by
  unfold duration
  have s := b.span g
  obtain ⟨_,pwr,time⟩ := s.time_fit
  have num : t^(d-50900000) ≤ t^d := Nat.pow_le_pow_right b.pos (Nat.sub_le _ _)
  obtain ⟨fine,short,eps,room,slack,small⟩ := s.precise num
  obtain ⟨pr,start,first,vg,_⟩ := g.price_steps b
  obtain ⟨prod,reach⟩ := b.products g
  exact ⟨s.params,pwr,fine,time,short,eps,room,by positivity,b.steps w,b.endpt g,prod,
    reach,slack,small,by rw [← pow_mul],prior.proportional g b floor,
    pr,start,first,vg,b.quota.2,b.rich g,b.total g⟩

end Front
end BGT.Gap.Power.Rotations
