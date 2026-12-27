/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnZero

/-! Converting scalar distance to a lower bound on bias. -/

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

omit [DecidableEq (Rot E)]


theorem return_distance [Nontrivial E] (s : ScalarList J K) (u : LineScalar J K N)
    (c : J*op X=op X*J) :
    1-bias J X ≤ ‖frame (op X-N)‖^2 := by
  let R := scaleMatrix J (ctau J (op X))
  have n : LineScalar J K (N-R) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      u.plus ((LineScalar.of_complex J K (ctau J (op X))).scale (-1))
  have j : J*deviation J X=deviation J X*J := by
    have h : J*R=R*J := by
      simp only [R,scaleMatrix,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
    rw [deviation,mul_sub,sub_mul,c,h]
  have o := LineScalar.blank s n j (deviation_zero s)
  have d : op X-N=deviation J X-(N-R) := by unfold deviation R; abel
  rw [d,frame_sub,norm_sub_sq_real,real_inner_comm (frame (N-R)),o,deviation_square s]
  have q : bias J X ≤ 1 := rotTrace_bound s X
  have p : 0 ≤ bias J X := norm_nonneg _
  nlinarith only [mul_nonneg p (sub_nonneg.mpr q),sq_nonneg ‖frame (N-R)‖]

end Front
end BGT.Gap.Power.Rotations
