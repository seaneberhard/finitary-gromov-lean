/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnRules

/-! Small changes of radius inside the chosen interval. -/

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


theorem move_index (big : 120000000 ≤ t) (l : 3 ≤ j) (v : j < k)
    (m : b₀ ≤ t^i₀) (o : i₀ ≤ t^2) (n : ℕ) :
    b₀*(heightN t j*n) ≤ heightN t k*n := by
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right n ?_
  refine (Nat.mul_le_mul_right _ (height_poly big m o l)).trans ?_
  rw [← sq]
  exact height_raise big v (by omega)

omit [FiniteDimensional ℝ E] in
theorem range_pair (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (l : 3 ≤ j) (v : j < k)
    (x : X ∈ normalRange D T q (heightN t j*n))
    (y : Y ∈ normalRange D T q (heightN t j*n)) :
    X⁻¹*Y ∈ normalRange D T q (heightN t k*n) := by
  refine range_le one ?_ (range_mul one (range_inv sym x) y)
  rw [← two_mul]
  exact move_index big l v (by rw [pow_one]; omega : 2 ≤ t^1) (one_le_pow₀ (by omega)) _

end Front
end BGT.Gap.Power.Rotations
