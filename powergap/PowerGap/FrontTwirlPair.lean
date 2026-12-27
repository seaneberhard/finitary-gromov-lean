/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlFactor

/-! Joint choice of a projection, a comparison law and two nested covering nets. -/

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


structure TraceFactors (μ : Law E) (P : Submodule ℝ E) (δ ε : ℝ) : Prop where
  tr : 1-δ ≤ tau P.starProjection
  mix : ∀ M N : E →L[ℝ] E, adjoint M=M → ‖M‖ ≤ 1 → ‖N‖ ≤ 1 →
    |tau (P.starProjection*M*twirl μ N)-tau (P.starProjection*M)*tau N| ≤
      2*ε+2*δ*|tau (P.starProjection*M)|

theorem Shield.factors [Nontrivial E]
    (v : Shield (relatives s B) t n (reachField η (tower t 22830000)) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n)
    (g : μ.Compares ((relatives s B)^(heightN t 600000*n*reachField η (tower t 22830000)))
      (sideErr t) (sideErr t) (sideErr t)) :
    TraceFactors μ P ((t:ℝ)^50000)⁻¹ (tower t 20000)⁻¹ := by
  have tp : 0 < t := by have := z.big;omega
  refine ⟨projection_lower v.rk tp,?_⟩
  intro M N sym u h
  obtain ⟨S,l,d,e⟩ := v.twirl m z r h g
  have b := trace_factor z.units l (v.central m z l) v.rk tp sym u d (twirl_contract μ h) e
  rw [twirl_trace] at b
  exact b

end Front
end BGT.Gap.Power.Rotations
