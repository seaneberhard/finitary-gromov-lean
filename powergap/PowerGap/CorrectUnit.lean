/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CentralPolar

/-! Correcting a family one imaginary unit at a time. Averaging and polar correction preserve all previously imposed anticommuting units. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] {J T K : E →L[ℝ] E} {δ ε : ℝ}

def evenPart (J T : E →L[ℝ] E) := (2:ℝ)⁻¹ • (T + -(J*T*J))

theorem Imaginary.even_bound (j : Imaginary J) (h : ‖T‖ ≤ 1) :
    ‖evenPart J T‖ ≤ 1 := by
  refine half_norm h ?_
  rw [norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) j.norm).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) j.norm).trans h)))

theorem Imaginary.even_comm (j : Imaginary J) (T : E →L[ℝ] E) :
    evenPart J T*J = J*evenPart J T := by
  have e : J*(J*T*J) = -(T*J) := by
    rw [← mul_assoc,← mul_assoc,j.square,neg_one_mul,neg_mul]
  rw [evenPart,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,neg_mul,mul_neg,e,
    mul_assoc (J*T),j.square,mul_neg_one,neg_neg,neg_neg,add_comm]

omit [FiniteDimensional ℝ E] in
theorem even_anti (anti : J*K = -(K*J)) (comm : T*K = K*T) :
    evenPart J T*K = K*evenPart J T := by
  have e : J*T*J*K = K*(J*T*J) := by
    rw [mul_assoc,anti,mul_neg,← mul_assoc (J*T) K J,mul_assoc J T K,comm,← mul_assoc J K T,anti,
      neg_mul,neg_mul,neg_neg,mul_assoc K J T,mul_assoc K (J*T) J,mul_assoc]
  rw [evenPart,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,comm,neg_mul,mul_neg,e]

theorem Imaginary.even_close (j : Imaginary J) (e : ‖J*T-T*J‖ ≤ ε) :
    ‖T - evenPart J T‖ ≤ ε := by
  have ep := (norm_nonneg _).trans e
  have h : ‖T+J*T*J‖ ≤ ε := by
    rw [show T+J*T*J = (J*T-T*J)*J by
      rw [sub_mul,mul_assoc T,j.square,mul_neg_one,sub_neg_eq_add,add_comm]]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) j.norm).trans e)
  rw [show T - evenPart J T = (2:ℝ)⁻¹ • (T+J*T*J) from
    sub_eq_iff_eq_add.mpr ((half_sum T (J*T*J)).symm.trans (add_comm _ _)),
    norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith

theorem correct_unit {W : Rot F} {L : E →ₗᵢ[ℝ] F} (j : Imaginary J)
    (h : ‖T‖ ≤ 1) (dp : 0 ≤ δ) (small : δ+ε ≤ 1/2)
    (approx : ∀ v, ‖W (L v)-L (T v)‖ ≤ δ*‖v‖)
    (comm : ‖J*T-T*J‖ ≤ ε) :
    ∃ U : Rot E, Shadows L W U (2*(δ+ε)) ∧ J*op U = op U*J ∧
      ∀ K : E →L[ℝ] E, adjoint K = -K → J*K = -(K*J) → T*K = K*T → K*op U = op U*K := by
  have ep := (norm_nonneg _).trans comm
  have a (v) : ‖W (L v) - L (evenPart J T v)‖ ≤ (δ+ε)*‖v‖ := by
    rw [← sub_add_sub_cancel _ (L (T v)),add_mul]
    refine (norm_add_le _ _).trans (add_le_add (approx v) ?_)
    rw [← map_sub,L.norm_map]
    exact ((T-evenPart J T).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (j.even_close comm) (norm_nonneg _))
  have low (v) : (1-(δ+ε))*‖v‖ ≤ ‖evenPart J T v‖ := by
    have e := (norm_sub_norm_le _ _).trans (a v)
    rw [W.norm_map,L.norm_map,L.norm_map] at e
    linarith
  obtain ⟨U,b,c⟩ := central_polar _ (add_nonneg dp ep) small (j.even_bound h) low
  refine ⟨U,?_,(c J j.skew (j.even_comm T)).symm,
    fun K k anti eq => (c K k (even_anti anti eq)).symm⟩
  intro v
  rw [← sub_add_sub_cancel _ (L (evenPart J T v)),two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (a v) ?_)
  rw [← map_sub,L.norm_map,norm_sub_rev]
  exact ((op U-evenPart J T).le_opNorm v).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

end BGT.Gap.Power.Rotations
