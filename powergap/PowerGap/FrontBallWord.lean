/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietBall

/-! Tracking the two words and their uniform commutation bounds. -/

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


structure BallWord (D : Finset (Rot E)) (L n : ℕ) (δ b : ℝ) (X : Rot E) : Prop where
  mem : X ∈ D^n
  bound : OnBall D L δ b X

omit [FiniteDimensional ℝ E] in
theorem BallWord.relax (x : BallWord D L₁ n δ b X)
    (o : 1 ∈ D) (e : L₂ ≤ L₁) (i : n ≤ k) (j : b ≤ a) : BallWord D L₂ k δ a X :=
  ⟨pow_subset_pow_right o i x.mem,x.bound.relax o e j⟩

theorem BallWord.turn (x : BallWord D L₁ n δ b X) (y : BallWord D L₁ n δ b Y)
    (sym : D⁻¹ = D) : BallWord D L₁ (4*n) δ (4*b) (turnComm X Y) := by
  refine ⟨by rw [show 4*n = 2*n+2*n by omega];exact turn_word sym x.mem y.mem,?_⟩
  rw [show 4*b = b+(b+b+b) by ring]
  exact x.bound.inv.mul ((y.bound.inv.mul x.bound).mul y.bound)

theorem OnBall.turn (y : OnBall D L₁ δ b Y) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ D^n) (e : L₂+2*n ≤ L₁) : OnBall D L₂ δ (2*b) (turnComm X Y) := by
  rw [turnComm,← mul_assoc,← mul_assoc,two_mul]
  exact (y.inv.conj o sym x e).mul (y.relax o (by omega) le_rfl)

end Front
end BGT.Gap.Power.Rotations
