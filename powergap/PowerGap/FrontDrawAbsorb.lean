/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDrawShift

/-! Transfer an estimate from all good pairs of words to the full average. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}


theorem draw_absorb (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (law : TravelLaw μ D Q J K l δ)
    (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4)
    (v : ∀ S, PolyTest 4 (4*dR E^6) (fun R => W R S))
    (d : 4*dR E ≤ 100^k) (o : 4+2*k ≤ l)
    (e₁ : 4*dR E^6*((n:ℝ)*δ) ≤ ε)
    (e₂ : weightCost (dR E) k*((n:ℝ)*δ) ≤ ε)
    (e₃ : exp (-(dR E/10^8))*weightBound (dR E) k ≤ ε) (ep : 0 ≤ ε)
    (small : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ‖cross M r.2 s.2‖ ≤ 1/100 → W r.2 s.2 ≤ ε) :
    twoDraw μ W ≤ 5*ε := by
  obtain ⟨X,r,g⟩ := draw_shift path sc f dim half p h c μ w b d
  have u : StableTest μ X l ((n:ℝ)*δ) := law.path r
  have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) law.pos
  have a := abs_le.mp ((shift_first u z (by omega) W v).trans e₁)
  have q := abs_le.mp ((shift_first u z o (charged W M k) (charged_test p k v)).trans e₂)
  linarith only [g,a.1,q.2,e₃,draw_pay μ M k w ep small,ep]

end Front
end BGT.Gap.Power.Rotations
