/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTravelEnd

/-! Words built from conjugates of separated rotations and their inverses. -/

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


inductive NormalWord (A T : Finset (Rot E)) : ℕ → Rot E → Prop
  | one : NormalWord A T 0 1
  | letter {V Z : Rot E} (v : V ∈ A) (z : Z ∈ T) : NormalWord A T 1 (V*Z*V⁻¹)
  | mul {n k : ℕ} {X Y : Rot E} (x : NormalWord A T n X) (y : NormalWord A T k Y) :
      NormalWord A T (n+k) (X*Y)
  | inv {n : ℕ} {X : Rot E} (x : NormalWord A T n X) : NormalWord A T n X⁻¹

omit [FiniteDimensional ℝ E]

omit [DecidableEq (Rot E)] in
theorem NormalWord.conj (u : NormalWord A₁ T n X) (h : ∀ V ∈ A₁, Y*V ∈ A₂) :
    NormalWord A₂ T n (Y*X*Y⁻¹) := by
  induction u with
  | one => simpa using (NormalWord.one (A:=A₂) (T:=T))
  | letter v z =>
    simpa only [mul_inv_rev,mul_assoc] using NormalWord.letter (h _ v) z
  | mul _ _ a b =>
    simpa only [mul_assoc,inv_mul_cancel_left] using a.mul b
  | inv _ a =>
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using a.inv

omit [DecidableEq (Rot E)] in
theorem NormalWord.mono (u : NormalWord A₁ T n X) (h : A₁ ⊆ A₂) :
    NormalWord A₂ T n X := by
  simpa using u.conj (Y:=1) (A₂:=A₂) (fun V v => by rw [one_mul];exact h v)

omit [DecidableEq (Rot E)] in
theorem NormalWord.turn (u : NormalWord A₁ T n X) (v : NormalWord A₁ T n Y) :
    NormalWord A₁ T (4*n) (turnComm X Y) := by
  rw [show 4*n = n+n+n+n by omega]
  exact ((u.inv.mul v.inv).mul u).mul v

theorem NormalWord.mem (u : NormalWord (D^m) T n X) (sym : D⁻¹ = D)
    (sub : T ⊆ D^m) : X ∈ D^(n*(3*m)) := by
  induction u with
  | one => simp
  | letter v z =>
    rw [show 1*(3*m) = m+2*m by omega]
    exact inner_word sym v (sub z)
  | mul _ _ a b => rw [add_mul,pow_add];exact mul_mem_mul a b
  | inv _ a => exact word_inv sym a

end Front
end BGT.Gap.Power.Rotations
