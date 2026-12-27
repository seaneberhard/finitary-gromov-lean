/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontStage

/-! A concrete reduction at ratio 15/7 from the two product estimates. This is a necessary condition. -/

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

def Goal15 (t : ℕ) := RotationPacking (2^(t^27188000)) (t^58260000) (2^(t^85448000))

theorem trouble_15 (big : 120000000 ≤ t) (bad : ¬ Goal15 t) :
    Trouble t 42724000 15536001 27187999 58260000 :=
    trouble (a:=11651997) (r:=42724000) (j:=15536001) (d:=58260000) (h:=27188000) (by omega) (by decide) (by omega) (by omega) (by decide)
      (by decide) bad

theorem stage_15 (old : Earlier H) (prior : Prior Q w z)
    (profile : Profile 58260000 27188000 w z 18 53935000 22852000)
    (range : 1500000 ≤ w ∧ w ≤ 1520000) (big : 120000000 ≤ t)
    (limit : 2^(2^64) ≤ t) (f₁ : H ≤ t) (f₂ : Q ≤ t)
    (bad : ¬ Goal15 t) : Remains t w := by
  obtain ⟨x,b⟩ := base_exists big limit
  have v := trouble_15 big bad
  obtain ⟨i,u,F,f,g,m,e,G,C,_,scale,c⟩ := v
  exact c.stage old prior profile range b f₁ f₂ scale.lower

theorem next_15 (old : Earlier H) (prior : Prior Q 1506598 4506600)
    (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t) (f₁ : H ≤ t) (f₂ : Q ≤ t)
    (bad : ¬ Goal15 t) : Remains t 1506598 :=
  stage_15 old prior next_profile (by decide) big limit f₁ f₂ bad


end Front
end BGT.Gap.Power.Rotations
