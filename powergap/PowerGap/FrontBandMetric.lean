/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandMotion

/-! The stable coordinates and exact restriction of the operator distance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]


theorem motion_chart (g : BandGroup e π₀) (v : E) :
    (bandMotion e π₀).act g *ᵥ chart e v = chart e (bandOp e π₀ g v) := row_action _ _ _

theorem motion_stable (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) (b : κ) :
    (bandMotion e π₀).stable (bandSet π₀ b) := by
  intro g u w
  obtain ⟨v,rfl⟩ := chart_surj e u
  let x : axis e (bandSet π₀ b) := ⟨v,(chart_axis _ _ _).mp w⟩
  rw [motion_chart,chart_axis]
  change bandOp e π₀ g (x:E) ∈ _
  rw [band_op_on]
  exact (g b x).prop

theorem band_distance_up (g h : BandGroup e π₀) (s : Finset ι) (p : 0 ≤ a)
    (w : ∀ x : E, x ∈ axis e s → ‖bandOp e π₀ g x-bandOp e π₀ h x‖ ≤ a*‖x‖) :
    (bandMotion e π₀).distance s g h ≤ a := by
  apply RealBlocks.Motion.upper _ p
  intro u z
  obtain ⟨v,rfl⟩ := chart_surj e u
  rw [motion_chart,motion_chart,chart_sub,mag_chart,mag_chart]
  exact w v ((chart_axis _ _ _).mp z)

theorem band_distance_low (g h : BandGroup e π₀) (s : Finset ι)
    (z : x ∈ axis e s) :
    ‖bandOp e π₀ g x-bandOp e π₀ h x‖ ≤ (bandMotion e π₀).distance s g h*‖x‖ := by
  have w := (bandMotion e π₀).attains g h ((chart_axis _ _ _).mpr z)
  rwa [motion_chart,motion_chart,chart_sub,mag_chart,mag_chart] at w

end Front
end BGT.Gap.Power.Rotations
