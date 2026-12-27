/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCore

/-! A concrete counterexample reduction at dimension to length ratio 23/10. No exclusion of the remaining case is assumed or asserted. -/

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

theorem Plan.bottleneck (plan : Plan d h r j a w z) (win : Window d h w z)
    (endpt : a+j+1 = h-1) (prior : Prior Q w z)
    (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t) (floor : Q ≤ t)
    (bad : ¬ RotationPacking (2^(t^h)) (t^d) (2^(t^(d+h)))) :
    Bottleneck t d h w := by
  obtain ⟨x,b⟩ := base_exists big limit
  have v := plan.opening prior big floor bad
  rw [endpt] at v
  obtain ⟨i,u,F,f₁,f₂,f₃,f₄,G,C,_,scale,m,large,eco⟩ := v
  rw [plan.bits] at m eco
  have cost := Nat.pow_le_pow_left scale.lower (d+h)
  exact ⟨u,F,f₁,f₂,f₃,f₄,G,C,scale.lower,m,eco,m.core prior win b floor large cost⟩

theorem previous_reduction (prior : Prior Q 1512398 4512400)
    (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t) (floor : Q ≤ t)
    (bad : ¬ RotationPacking (2^(t^25980500)) (t^59755150) (2^(t^85735650))) :
    Bottleneck t 59755150 25980500 1512398 :=
  previous_plan.bottleneck previous_window (by decide) prior big limit floor bad

theorem second_reduction (prior : Prior Q 1506598 4506600)
    (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t) (floor : Q ≤ t)
    (bad : ¬ RotationPacking (2^(t^25947100)) (t^59678330) (2^(t^85625430))) :
    Bottleneck t 59678330 25947100 1506598 :=
  second_plan.bottleneck second_window (by decide) prior big limit floor bad

end Front
end BGT.Gap.Power.Rotations
