/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridReady

/-! The projected trace implication with the packing and word budgets discharged. -/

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


def PowersOn (X : Rot E) (P : Submodule ℝ E) (n l : ℕ) : Prop :=
  0 < l ∧ l ≤ finrank ℝ E ∧ 0 < n ∧
  dR E-realTr P.starProjection ≤ 1/10^24/4*dR E ∧
  dR E * (∑ k ∈ range l, tau (P.starProjection*op (X^k))^2) ≤ 1/10^24/16*l*n

theorem FieldDesign.grid_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (grid : GridCovers t n A) (floor : 53000000 ≤ A) (inc : finrank ℝ E*t^4 ≤ t^A)
    (pow : PowersOn X P n l)
    (v : AtMost ((relatives s B)^windowN t 22710000 η) T (heightN t 22700000) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t 22710000 η) T
      (heightN t 22700000) Y)
    (sep : UDSeparated A₁ (2*gridTheta t)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(t^(A+3)) := by
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨plan,f,h,c,u⟩ := grid.ready z.big g d z.dim floor inc
  obtain ⟨pl,le,pn,hi,wt⟩ := pow
  have b : FitsBands X plan :=
    bands_from_powers pl le pn (by rw [c]; exact hi) (by rw [c]; exact wt)
  have fine : plan.η ≤ cellRadius E := h.le.trans (grid_radius z.big g d z.dim)
  rw [← h] at sep
  obtain ⟨C,a,b,e⟩ := m.many_conjugates z f fine b v w sep
  exact ⟨C,a,b,e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))⟩

end Front
end BGT.Gap.Power.Rotations
