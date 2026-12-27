/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnComm

/-! Positivity of the trace pairing with a word in an operator ball. -/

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


omit [FiniteDimensional ℝ E] in
theorem near_positive (s : ‖offset X‖ ≤ 1/2) (v : E) :
    ‖v‖^2 ≤ 2*⟪op X v,v⟫ := by
  have h := (abs_real_inner_le_norm (offset X v) v).trans (mul_le_mul_of_nonneg_right
    (((offset X).le_opNorm v).trans (mul_le_mul_of_nonneg_right s (norm_nonneg _)))
    (norm_nonneg _))
  rw [offset,sub_apply,show (1:E →L[ℝ] E) v = v by rfl,inner_sub_left,real_inner_self_eq_norm_sq,abs_le] at h
  linarith only [h.1]

theorem turn_lower (s : ‖offset X‖ ≤ 1/2) (M : E →L[ℝ] E) :
    ‖M‖^2 ≤ 2*realTr (adjoint M*(op X*M)) := by
  let e := stdOrthonormalBasis ℝ E
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_lt_vec M) 2).trans ?_
  rw [vec_norm e,realTr_basis e,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  change _ ≤ 2*⟪(adjoint M) (op X (M (e i))),e i⟫
  rw [adjoint_inner_left]
  exact near_positive s _

end Front
end BGT.Gap.Power.Rotations
