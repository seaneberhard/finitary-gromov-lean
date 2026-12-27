/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSquareRows

/-! Cost of a commutator with a relative draw from the short law. -/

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

omit [FiniteDimensional ℝ E] in
theorem range_comm (big : 120000000 ≤ t) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (r : 0 < n) (h : 3 ≤ l)
    (x : X ∈ normalRange D T q (heightN t l*n)) (y : Y ∈ D^(2*q)) :
    ⁅X,Y⁆ ∈ normalRange D T q (heightN t (l+1)*n) := by
  have m := range_mul o x (range_act o sym (range_inv sym x) y)
  rw [commutatorElement_def,mul_assoc X Y,mul_assoc X (Y*X⁻¹)]
  refine range_le o ?_ m
  have w := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t l)) (by omega)
    (by omega : l < l+1) (by decide : 6 ≤ 80000))
  rw [mul_assoc] at w
  have p := Nat.mul_pos (height_pos t l) r
  omega

end Front
end BGT.Gap.Power.Rotations
