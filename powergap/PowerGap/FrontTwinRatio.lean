/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwinFine
public import PowerGap.FrontTwinHit

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! A counterexample at ratio eleven to five reaches one of the two tests. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

def Goal11 (t : ℕ) := RotationPacking (2^(t^27188000)) (t^59813600) (2^(t^87001600))

theorem trouble_11 (big : 120000000 ≤ t) (bad : ¬ Goal11 t) :
    Trouble t 43500800 16312801 27187999 59813600 :=
    trouble (a:=10875197) (r:=43500800) (j:=16312801) (d:=59813600) (h:=27188000)
      (by omega) (by decide) (by omega) (by omega) (by decide) (by decide) bad

end

end Front
end BGT.Gap.Power.Rotations
