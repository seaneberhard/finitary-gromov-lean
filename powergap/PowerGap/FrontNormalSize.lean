/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontColumnEnergy

/-! Lengths, translation and Hilbert--Schmidt distances for a local family. -/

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


def AtMost (A T : Finset (Rot E)) (n : ℕ) (X : Rot E) : Prop :=
  ∃ j ≤ n, NormalWord A T j X

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]

theorem AtMost.weaken (u : AtMost A₁ T n X) (l : n ≤ k) (f : A₁ ⊆ A₂) :
    AtMost A₂ T k X := by
  obtain ⟨i,a,b⟩ := u
  exact ⟨i,a.trans l,b.mono f⟩

theorem AtMost.mul (u : AtMost A₁ T n X) (v : AtMost A₁ T k Y) :
    AtMost A₁ T (n+k) (X*Y) := by
  obtain ⟨i,a,b⟩ := u
  obtain ⟨j,c,d⟩ := v
  exact ⟨i+j,Nat.add_le_add a c,b.mul d⟩

theorem AtMost.inv (u : AtMost A₁ T n X) : AtMost A₁ T n X⁻¹ := by
  obtain ⟨i,a,b⟩ := u
  exact ⟨i,a,b.inv⟩

theorem AtMost.one (A T : Finset (Rot E)) (n : ℕ) : AtMost A T n 1 :=
  ⟨0,Nat.zero_le _,.one⟩

theorem shift_distance (X Y Z : Rot E) : ‖op (Z*X)-op (Z*Y)‖ = ‖op X-op Y‖ := by
  rw [map_mul,map_mul,← mul_sub,op_left]

end Front
end BGT.Gap.Power.Rotations
