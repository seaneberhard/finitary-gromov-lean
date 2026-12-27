/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalWord

/-! Two uses of the on-ball test for normal words. -/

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


theorem NormalWord.test (u : NormalWord (D^m) T n X)
    (one : 1 ∈ D) (sym : D⁻¹ = D)
    (w : ∀ Z ∈ T, OnBall D L₁ δ ε Z) (len : L₂+2*m ≤ L₁) :
    OnBall D L₂ δ ((n:ℝ)*ε) X := by
  induction u with
  | one =>
    intro Y _ _
    simp [commError]
  | @letter V Z v z =>
    rw [Nat.cast_one,one_mul]
    have h := (w _ z).conj one sym (word_inv sym v) len
    rwa [inv_inv] at h
  | mul _ _ a b =>
    rw [Nat.cast_add,add_mul]
    exact a.mul b
  | inv _ a => exact a.inv

omit [FiniteDimensional ℝ E] in
theorem NormalWord.lift (u : NormalWord (D^m) T n X)
    (one : 1 ∈ D) (h : Y ∈ D^k) (len : k+m ≤ l) :
    NormalWord (D^l) T n (Y*X*Y⁻¹) := by
  apply u.conj
  intro V v
  apply pow_subset_pow_right one len
  rw [pow_add]
  exact mul_mem_mul h v

omit [FiniteDimensional ℝ E] in
theorem NormalWord.back (u : NormalWord (D^m) T n X)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (h : Y ∈ D^k) (len : k+m ≤ l) :
    NormalWord (D^l) T n (Y⁻¹*X*Y) := by
  simpa only [inv_inv] using u.lift one (word_inv sym h) len

end Front
end BGT.Gap.Power.Rotations
