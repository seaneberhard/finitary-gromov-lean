/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCosDouble

/-! A lower bound on the cosine kernel for neighboring eigenvalues. -/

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


theorem cos_kernel_diag (h : Diagonal e (cosOp X) c₁) (i : ι) (l : ℕ) :
    (l:ℝ)^2 / 2 ≤ cosKernel l (c₁ i) (c₁ i) := by
  have r := sq_nonneg ‖∑ n ∈ range l, op (X^(n*2)) (e i)‖
  rw [← real_inner_self_eq_norm_sq] at r
  have a (n k : ℕ) : lagIndex (n*2) (k*2) = lagIndex n k * 2 := by
    unfold lagIndex; omega
  rw [sum_inner] at r
  simp only [inner_sum,rotate_cosine h,a,cosine_double h,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,← mul_sum] at r
  unfold cosKernel
  simp only [← sq]
  linarith only [r]

theorem cosine_compare (a₀ : |a| ≤ 1) (b₀ : |b| ≤ 1) (p : k ≤ l)
    (sm : (l:ℝ)^2*|a-b| ≤ 1/4) :
    turnCos k a * turnCos k a - turnCos k a * turnCos k b ≤ 1/4 := by
  rw [← mul_sub,← turnSlope_eq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (turnCos_le _ a₀) (mul_le_mul_of_nonneg_left
    ((turnSlope_le k a₀ b₀).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr p) 2)) (abs_nonneg _)) (by positivity) zero_le_one).trans ?_
  rw [one_mul,mul_comm];exact sm

theorem cos_kernel_near (h : Diagonal e (cosOp X) c₁) (i j : ι)
    (sm : (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4) :
    (l:ℝ)^2/4 ≤ cosKernel l (c₁ i) (c₁ j) := by
  have a : cosKernel l (c₁ i) (c₁ i) - cosKernel l (c₁ i) (c₁ j) ≤
      ∑ _ ∈ range l, ∑ _ ∈ range l, (1:ℝ)/4 := by
    unfold cosKernel
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro n hn
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro k hk
    apply cosine_compare (cosOp_unit h _) (cosOp_unit h _) _ sm
    simp only [mem_range] at hn hk
    unfold lagIndex;omega
  simp only [sum_const,card_range,nsmul_eq_mul] at a
  linarith only [a,cos_kernel_diag h i l]

end Front
end BGT.Gap.Power.Rotations
