/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnWord

/-! Commuting uniformly with small words, and stability under products and conjugation. -/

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

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}


def OnBall (D : Finset (Rot E)) (L : ℕ) (δ ε : ℝ) (Y : Rot E) :=
  ∀ X ∈ D^L, ‖offset X‖ ≤ δ → commError (op Y) X ≤ ε

omit [FiniteDimensional ℝ E] in
theorem OnBall.relax (h : OnBall D L₁ δ a Y) (o : 1 ∈ D)
    (le : L₂ ≤ L₁) (inc : a ≤ b) : OnBall D L₂ δ b Y :=
  fun _ m n => (h _ (pow_subset_pow_right o le m) n).trans inc

omit [FiniteDimensional ℝ E] in
theorem OnBall.mul (h : OnBall D L₁ δ a Y)
    (g : OnBall D L₁ δ b Z) : OnBall D L₁ δ (a+b) (Y*Z) := by
  intro X m n
  rw [map_mul]
  have k := commError_mul (h X m n) (g X m n) (norm_op Y) (norm_op Z)
  rwa [one_mul,mul_one,add_comm] at k

theorem OnBall.inv (h : OnBall D L₁ δ a Y) : OnBall D L₁ δ a Y⁻¹ := by
  intro X m n
  rw [← reverse_adj,commError_adjoint]
  exact h X m n

omit [FiniteDimensional ℝ E] in
theorem OnBall.conj (h : OnBall D L₁ δ a Y) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (v : X ∈ D^n) (le : L₂+2*n ≤ L₁) : OnBall D L₂ δ a (X⁻¹*Y*X) := by
  intro Z m k
  rw [inner_error]
  exact h _ (pow_subset_pow_right o le (inner_word sym v m)) (by rwa [inner_offset])

end Front
end BGT.Gap.Power.Rotations
