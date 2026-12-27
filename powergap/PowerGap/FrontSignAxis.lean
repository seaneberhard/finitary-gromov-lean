/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignExp

/-! Flat sign vectors in a real orthonormal basis. -/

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


omit [FiniteDimensional ℝ E]

def signAxis (b₀ : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → Bool) : E :=
  ∑ i, rademacher (w i) • b₀ i

theorem sign_axis_norm (b₀ : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → Bool) :
    ‖signAxis b₀ w‖^2 = (n:ℝ) := by
  have h (i : Fin n) : ⟪signAxis b₀ w,b₀ i⟫ = rademacher (w i) := by
    rw [signAxis,sum_inner]
    simp [real_inner_smul_left,b₀.inner_eq_ite]
  rw [← real_inner_self_eq_norm_sq,← b₀.sum_inner_mul_inner]
  calc
    _ = ∑ _i : Fin n, (1:ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [real_inner_comm (signAxis b₀ w),h]
      cases w i <;> norm_num [rademacher]
    _ = _ := by simp

theorem axis_square (b₀ : OrthonormalBasis (Fin n) ℝ E) (y : E) (c : ℝ) :
    ∑ i, (c*⟪b₀ i,y⟫)^2 = c^2*‖y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b₀.sum_inner_mul_inner,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,real_inner_comm (b₀ i),sq ⟪b₀ i,y⟫]

theorem sign_axis_exp (b₀ : OrthonormalBasis (Fin n) ℝ E) (p : ‖y‖ ≤ 1) (a c : ℝ) :
    ∑ w : Fin n → Bool, exp (a*⟪c • signAxis b₀ w,y⟫) ≤
      (Fintype.card (Fin n → Bool):ℝ)*exp ((a*c)^2) := by
  have i := sign_exp (fun i => (a*c)*⟪b₀ i,y⟫)
  rw [axis_square] at i
  refine le_trans ?_ (i.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg y) p)))
    (Nat.cast_nonneg _)))
  apply le_of_eq
  apply sum_congr rfl
  intro w _
  rw [real_inner_smul_left,signAxis,sum_inner,Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left]
  ring

end Front
end BGT.Gap.Power.Rotations
