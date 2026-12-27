/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLongScreen

/-! For all but a small charge, a commutator has light bands at the long scale. -/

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

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}


open scoped commutatorElement

theorem FieldDesign.arc [Nontrivial E] (m : FieldDesign t p D T J K Q law η)
    (g : ProbeSpace t) (a : Adjusted t (finrank ℝ E) u) (high : t^53999000 < finrank ℝ E)
    (s : ScalarList J K) (x : Commute J (op X)) (b : TwoTraces J X) :
    ∃ F : Rot E → ℝ, (∀ U, 0 ≤ F U) ∧ (symLaw law).mean F ≤ (power t 12500000)⁻¹ ∧
      ∀ U, Commute J (op U) → F U ≤ 1 → LightAt ⁅X,U⁆ t 13200000 := by
  obtain ⟨h,c,d,e⟩ := a.window
  obtain ⟨R,v⟩ := Sketch.shield Q (units4 J K)
  have z := m.long_rows a s (norm_op X) (show ‖adjoint (op X)‖ ≤ 1 by
    rw [adj_op_inv]; exact norm_op _) v c e
  exact ⟨_,fun _ => scaledErrors_nonneg a.huge _ _,row_price a z,
    fun _ y w => long_light g a high m.rank v s x y b d w⟩

end Front
end BGT.Gap.Power.Rotations
