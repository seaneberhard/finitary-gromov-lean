/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCosPair

/-! Double angle and positivity of the product kernel, over the reals. -/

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

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}


omit [FiniteDimensional ℝ E] in
theorem double_cos_op (X : Rot E) :
    cosOp (X^2) = (2:ℝ) • (cosOp X * cosOp X) - 1 := by
  simpa only [Nat.zero_add,pow_zero,cosOp_one,pow_one] using cosOp_rec X 0

omit [FiniteDimensional ℝ E] in
theorem cosine_double (h : Diagonal e (cosOp X) c₁) (i : ι) (n : ℕ) :
    turnCos (n*2) (c₁ i) = 2*turnCos n (c₁ i)^2 - 1 := by
  have a := cosOp_eval h (n*2) i
  rw [pow_mul,double_cos_op,sub_apply,smul_apply] at a
  change (2:ℝ) • cosOp (X^n) (cosOp (X^n) (e i)) - e i = _ at a
  rw [cosOp_eval h,map_smul,cosOp_eval h] at a
  have b := congrArg (fun v => ⟪v,e i⟫) a
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one] at b
  linarith only [b]

def cosKernel (l : ℕ) (a b : ℝ) :=
  ∑ n ∈ range l, ∑ k ∈ range l, turnCos (lagIndex n k) a*turnCos (lagIndex n k) b

theorem cos_kernel_pos (h : Diagonal e (cosOp X) c₁) (i j : ι) (l : ℕ) :
    0 ≤ cosKernel l (c₁ i) (c₁ j) := by
  let u (n : ℕ) := op (X^n) (e i) ⊗ₜ[ℝ] op (X^n) (e j)
  have r := sq_nonneg ‖∑ n ∈ range l, u n‖
  rw [← real_inner_self_eq_norm_sq] at r
  rw [sum_inner] at r
  simpa only [cosKernel,u,inner_sum,inner_tmul,rotate_cosine h] using r

end Front
end BGT.Gap.Power.Rotations
