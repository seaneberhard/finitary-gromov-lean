/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReduced

/-! A counterexample reduction at dimension to length ratio 23/10, conditional on the smaller packing estimate. -/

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

variable {Q t d h r a w z : ℕ}

structure Plan (d h r j a w z : ℕ) : Prop where
  ratio : 10*d = 23*h
  bits : 2*r = d+h
  pos : 0 < r
  width : 2*r+1 ≤ 120000000
  many : j ≤ 120000000
  room : a+j+2 ≤ h
  endpt : d < r+j
  lo : 20 < 17*w
  space : 17*w < a+j+1
  save : 19*z+30 ≤ 2*r
  cap : 2*r+4 ≤ 19*(z+4)

theorem Plan.opening (plan : Plan d h r j a w z) (prior : Prior Q w z)
    (big : 120000000 ≤ t) (floor : Q ≤ t)
    (bad : ¬ RotationPacking (2^(t^h)) (t^d) (2^(t^(d+h)))) :
    Reduced t r j (a+j+1) d w := by
  rw [← plan.bits] at bad
  have four : 4 ≤ t := by omega
  have tr := trouble four plan.pos (plan.width.trans big) (plan.many.trans big)
    plan.room plan.endpt bad
  exact tr.reduced prior four floor plan.lo plan.space plan.save plan.cap

theorem previous_plan :
    Plan 59755150 25980500 42867825 16887326 9093172 1512398 4512400 := by
  constructor <;> decide

theorem second_plan :
    Plan 59678330 25947100 42812715 16865616 9081482 1506598 4506600 := by
  constructor <;> decide

/-- Numerical slack in the split, first trace and compressed-discard budgets.
The fourth inequality exhibits failure of the old direct price at the same parameters. -/
theorem plan_comparison (d h r : ℕ)
    (sel : (d = 59755150 ∧ h = 25980500 ∧ r = 42867825) ∨
           (d = 59678330 ∧ h = 25947100 ∧ r = 42812715)) :
    d-50900000+17000000 < h ∧ d-h < 2*17000000 ∧
    50900000 < (51000000:ℕ) ∧ 2*r < 2*50900000 ∧ 2*h < d := by
  omega

end Front
end BGT.Gap.Power.Rotations
