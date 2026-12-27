/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCodeBound

/-! Local coordinates for a normalized-small family of normal words. -/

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


theorem FieldDesign.code_pair (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22704000) X)
    (v : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22704000) Y)
    (r : ‖vec (offset X)‖^2 ≤ dR E/10^20)
    (e : ‖vec (offset Y)‖^2 ≤ dR E/10^20)
    (l : ‖vec (op X-op Y)‖^2 ≤ dR E/10^20)
    (h : x ∈ Qᗮ) (a : ‖x‖ = 1) :
    ‖op X-op Y‖ ≤ 3*‖lineCode J K x X-lineCode J K x Y‖ + (tower t 22704000)⁻¹ := by
  have j := height_factor z.big (le_refl (heightN t 22704000)) (by decide)
    (by decide : 22704000 < 22706000) (by decide : 2 ≤ 80000)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have q := pow_subset_pow_right o (window_mono z.big (by decide : 22710000 ≤ 22712000) η)
  obtain ⟨i,c,g⟩ := v.inv.mul u
  obtain ⟨_,d₁,w₁⟩ := u
  obtain ⟨_,d₂,w₂⟩ := v
  have t₁ := m.normal_spread z g (by omega) (by rwa [relative_hs])
  have t₂ := m.normal_off z (w₁.mono q) (by omega) r
  have t₃ := m.normal_off z (w₂.mono q) (by omega) e
  obtain ⟨f,k⟩ := line_cost z.big
  have y := line_records z.units m.field (pulse_ranks z.big z.high.le m.rank).1
    (inv_nonneg.mpr (tower_pos _ _).le) t₂ t₃ t₁ (inv_nonneg.mpr (tower_pos _ _).le) f h a
  linarith only [y,k]

end Front
end BGT.Gap.Power.Rotations
