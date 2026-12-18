/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PowerPhase
public import PowerGap.ScalarPhase

/-! Twisting by the chosen scalar makes the initial powers close to the identity in normalized mean square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

theorem frame_gram (h : adjoint X*X = 1) (Y : E →L[ℝ] E) :
    ‖frame (X*Y)‖ = ‖frame Y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frame_square,frame_square,transpose_mul,mul_assoc,← mul_assoc (adjoint X),h,one_mul]

theorem unitary_power (h : adjoint X*X = 1) (j : ℕ) : adjoint (X^j)*X^j = 1 := by
  induction j with
  | zero => rw [pow_zero,adj_id,one_mul]
  | succ j ih =>
    rw [pow_succ',transpose_mul,mul_assoc,← mul_assoc (adjoint X),h,one_mul,ih]

theorem twist_frame (s : ScalarList J K) (a : J = 0 → u.im = 0) (b : ‖u‖ = 1)
    (c : Commute J (op V)) (j : ℕ) :
    ‖frame ((adjoint (scaleMatrix J u)*op V)^j-1)‖ =
    ‖frame (op (V^j)-scaleMatrix J (u^j))‖ := by
  let R := scaleMatrix J u
  have e := scale_unit s a b
  have d : Commute R (adjoint R*op V) := by
    have k : Commute R (adjoint R) := e.2.trans e.1.symm
    exact k.mul_right (scale_central c _)
  rw [← frame_gram (unitary_power e.1 j),mul_sub,mul_one,← d.mul_pow,← mul_assoc,e.2,
    one_mul,map_pow,scale_nat s a]

variable [Nontrivial E]

theorem frame_scalar_approx (s : ScalarList J K) (a : 0 ≤ ε) (b : 1-bias J V ≤ ε^2)
    (c : ‖rotTrace J V-u‖ ≤ 25*ε) :
    ‖frame (op V-scaleMatrix J u)‖ ≤ 27*ε := by
  have h : ‖frame (deviation J V)‖ ≤ 2*ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [deviation_square s]
    nlinarith only [b,sq_nonneg (bias J V-1),sq_nonneg ε]
  have d := (frame_small _).trans ((scale_difference (scalar_cases s).1 (rotTrace J V) u).trans c)
  rw [deviation,frame_sub] at h
  rw [frame_sub] at d ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h d).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations
