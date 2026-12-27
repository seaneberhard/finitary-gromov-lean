/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTotalTest

/-! A conjugate difference has zero trace against every commuting scalar. -/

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


theorem twist_cancel (X : Rot E) (j : J*op Z = op Z*J) (k : K*op Z = op Z*K) :
    TwistZero J K (op (Z⁻¹*X*Z)-op X) := by
  intro M l
  have h := congrArg (adjoint (E:=E) (F:=E)) (l.comm j k)
  rw [transpose_mul,transpose_mul,reverse_adj] at h
  rw [map_mul op,map_mul op,mul_sub,map_sub,← mul_assoc,← mul_assoc,← h,
    mul_assoc (op Z⁻¹),realTr_comm _ (op Z),← mul_assoc,← map_mul,mul_inv_cancel,
    map_one,one_mul,sub_self]

theorem conjugate_entry (X Z : Rot E) (x y : E) :
    ⟪(op (Z⁻¹*X*Z) - op X) x,y⟫ =
      ⟪X (Z x-x),Z y⟫ + ⟪X x,Z y-y⟫ := by
  rw [map_mul,map_mul,mul_assoc,← reverse_adj,sub_apply,inner_sub_left]
  change ⟪(adjoint (op Z)) (X (Z x)),y⟫-⟪X x,y⟫ = _
  rw [adjoint_inner_left,op_apply,map_sub,inner_sub_left,inner_sub_right]
  ring

theorem quiet_corner (X : Rot E) (v : ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖) (p : 0 ≤ b) :
    SmallCorner Q (op (Z⁻¹*X*Z)-op X) (2*b) := by
  intro x h y g n m
  rw [conjugate_entry,two_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [X.norm_map,Z.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) m).trans
      ((v x h).trans (mul_le_of_le_one_right p n))
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) n).trans
    ((v y g).trans (mul_le_of_le_one_right p m))

end Front
end BGT.Gap.Power.Rotations
