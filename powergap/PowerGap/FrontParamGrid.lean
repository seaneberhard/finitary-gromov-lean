/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontParamPrice

/-! The joint grid at a variable power of the base. -/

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

theorem Base.steps_p (b : Base t x) (w j : ℕ) :
    (((2:ℕ)^(t^(j*w)))^2)^16000000 ≤ 2^(t^(j*w+1)) := by
  have h := b.big
  rw [← pow_mul,← pow_mul,pow_succ t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

def duration_p (t w j : ℕ) := 2^(t^(j*w+1))

theorem build_grid_p (prior : Prior Q w z) (g : Profile d h w z j r a)
    (b : Base t x) (floor : Q ≤ t) :
    Grid x (t^d) (8*t^(j*w+1)) (t^(d+h-20)) (duration_p t w j)
      (t^(d-r)) (t^(j*3000000)) (2^(t^(j*w))) (t^j) 3000000
      (z-3000000+1) 1500000 ((2^(t^(j*w)))^2) 16000000
      (((duration_p t w j:ℝ)^12)⁻¹) (((duration_p t w j:ℝ)^4)⁻¹) := by
  unfold duration_p
  have s := b.span_p g
  obtain ⟨_,pwr,time⟩ := s.time_fit
  have num : t^(d-r) ≤ t^d := Nat.pow_le_pow_right b.pos (Nat.sub_le _ _)
  obtain ⟨fine_p,short,eps,room,slack,small⟩ := s.precise num
  obtain ⟨pr,start,first,vg,_⟩ := g.price_steps_p b
  obtain ⟨prod,reach⟩ := b.products_p g
  exact ⟨s.params,pwr,fine_p,time,short,eps,room,by positivity,b.steps_p w j,b.endpt_p g,prod,
    reach,slack,small,by rw [← pow_mul],prior.proportional_p g b floor,
    pr,start,first,vg,b.quota.2.trans (Nat.pow_le_pow_right b.pos g.index),b.rich_p g,b.total_p g⟩


end Front
end BGT.Gap.Power.Rotations
