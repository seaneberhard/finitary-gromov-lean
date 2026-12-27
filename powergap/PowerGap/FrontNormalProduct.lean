/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalNear

/-! An operator norm test for pairs whose commutator belongs to the fixed ball. -/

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


theorem offset_reverse (X Y : Rot E) :
    ‖offset Y*offset X‖ = ‖offset X*offset Y‖ := by
  have a : adjoint (offset X) = -(op X⁻¹*offset X) := by
    rw [offset,map_sub,adjoint_one,reverse_adj,mul_sub,← map_mul,inv_mul_cancel,map_one,
      mul_one,neg_sub]
  have b : adjoint (offset Y) = -(offset Y*op Y⁻¹) := by
    rw [offset,map_sub,adjoint_one,reverse_adj,sub_mul,← map_mul,mul_inv_cancel,map_one,
      one_mul,neg_sub]
  rw [← adjoint.norm_map (offset Y*offset X),transpose_mul,a,b,neg_mul_neg,mul_assoc,
    op_left,← mul_assoc,op_right]

theorem offset_product (X Y : Rot E) :
    commError (op X) Y ≤ 2*‖offset X*offset Y‖ := by
  have e : offset X*offset Y-offset Y*offset X = op X*op Y-op Y*op X := by
    simp only [offset,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [commError,← e,two_mul,← offset_reverse X Y]
  exact (norm_sub_le _ _).trans_eq (by rw [offset_reverse])

theorem cross_product (X R S : Rot E) :
    ‖cross (halfOffset X) R S‖ =
      (1/4:ℝ)*‖offset (R⁻¹*X*R)*offset (S⁻¹*X*S)‖ := by
  have e : offset (R⁻¹*X*R)*offset (S⁻¹*X*S) =
      op R⁻¹*(offset X*op (R*S⁻¹)*offset X)*op S := by
    simp only [offset,shift_back,back,reverse_adj,map_mul (op (E:=E)) R S⁻¹]
    simp only [mul_assoc]
  rw [e,op_right,op_left,cross,halfOffset,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,smul_smul,norm_smul]
  norm_num

theorem cross_good (X R S : Rot E)
    (h : ‖cross (halfOffset X) R S‖ ≤ 1/100) :
    commError (op (R⁻¹*X*R)) (S⁻¹*X*S) ≤ 1/8 := by
  rw [cross_product] at h
  exact (offset_product _ _).trans (by linarith only [h])

end Front
end BGT.Gap.Power.Rotations
