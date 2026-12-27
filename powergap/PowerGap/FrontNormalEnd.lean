/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalUpgrade

/-! The normalized ball commutes with the longer normal alphabet. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}


theorem FieldDesign.normalized_gap (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 22710000 η) T n X)
    (le : n ≤ heightN t 22706000)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    ‖offset X‖ ≤ 1/8 ∧
    ∀ k ≤ heightN t 22708000, ∀ Y, NormalWord ((relatives s B)^windowN t 22718000 η) T k Y →
      commError (op X) Y ≤ (tower t 22716000)⁻¹ := by
  have a := m.normal_upgrade z u le h
  have b := window_mono z.big (by decide : 22710000 ≤ 22718000) η
  exact ⟨a,fun _ e _ v => m.normal_commute z
    (u.mono (pow_subset_pow_right (rel_one z.ne) b)) v
    (le.trans (height_le z.big (by decide))) e a⟩

end Front
end BGT.Gap.Power.Rotations
