/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalRange

/-! External conjugation and taking powers in the simultaneous range. -/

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


omit [FiniteDimensional ℝ E]

theorem range_act (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q n) (y : Y ∈ D^(m*q)) :
    Y*X*Y⁻¹ ∈ normalRange D T q (n+2*m) := by
  obtain ⟨a,j,h,w⟩ := in_range.mp x
  rw [in_range,add_mul,mul_assoc]
  constructor
  · rw [show n*q+2*(m*q)=m*q+n*q+m*q by omega,pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul y a) (word_inv sym y)
  exact ⟨j,by omega,w.lift one y (by omega)⟩

theorem range_pow (one : 1 ∈ D) (x : X ∈ normalRange D T q n) (k : ℕ) :
    X^k ∈ normalRange D T q (k*n) := by
  induction k with
  | zero => rw [pow_zero];exact range_one one _ _ _
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact range_mul one ih x

theorem range_normal (one : 1 ∈ D) (x : X ∈ normalRange D T (reachField η (tower t 22830000)) n)
    (big : 120000000 ≤ t) (l : n ≤ heightN t 22700000) :
    AtMost (D^windowN t 22710000 η) T (heightN t 22700000) X :=
  (in_range.mp x).2.weaken l (pow_subset_pow_right one
    (Nat.mul_le_mul_right _ (l.trans (height_le big (by decide)))))

end Front
end BGT.Gap.Power.Rotations
