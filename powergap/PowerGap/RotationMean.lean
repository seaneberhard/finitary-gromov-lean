/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LargeOrbit

/-! Squared normalized Hilbert–Schmidt norm of the mean of a finite family of orthogonal transformations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

def rotMean (a : Finset (Rot E)) := (a.card : ℝ)⁻¹ • ∑ X ∈ a, op X

def meanScore (a : Finset (Rot E)) := ‖frame (rotMean a)‖^2

omit [FiniteDimensional ℝ E] in
theorem small_rotMean (h : a.Nonempty) : ‖rotMean a‖ ≤ 1 := by
  rw [rotMean,norm_smul,Real.norm_of_nonneg (by positivity)]
  have l := sum_le_sum (s := a) fun i _ => norm_op i
  rw [sum_const,nsmul_eq_mul,mul_one] at l
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans l) (by positivity)).trans_eq
    (inv_mul_cancel₀ (by exact_mod_cast h.card_pos.ne'))

theorem meanScore_nonneg (a : Finset (Rot E)) : 0 ≤ meanScore a := sq_nonneg _

theorem meanScore_le (h : a.Nonempty) : meanScore a ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans (small_rotMean h)) 2).trans_eq (one_pow _)

omit [FiniteDimensional ℝ E] in
theorem mean_trace (a : Finset (Rot E)) : (𝔼 X ∈ a, tau (op X)) = tau (rotMean a) := by
  rw [rotMean,map_smul,map_sum,smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

omit [FiniteDimensional ℝ E] in
theorem mean_linear (a : Finset (Rot E)) (M T : E →L[ℝ] E) :
    (𝔼 X ∈ a, tau (M * op X * T)) = tau (M * rotMean a * T) := by
  rw [rotMean,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,map_smul,map_sum,
    smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

theorem mean_adjoint (a : Finset (Rot E)) (M T : E →L[ℝ] E) :
    (𝔼 X ∈ a, tau (M * op X⁻¹ * T)) = tau (M * adjoint (rotMean a) * T) := by
  simp only [rotMean,map_smul,map_sum,adj_op_inv]
  rw [mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,map_smul,map_sum,
    smul_eq_mul,expect_eq_sum_div_card,div_eq_inv_mul]

theorem mean_dot (a : Finset (Rot E)) (M : E →L[ℝ] E) :
    (𝔼 X ∈ a, ⟪point X,frame M⟫) = ⟪frame (rotMean a),frame M⟫ := by
  simpa only [point,frame_inner,adj_op_inv,one_mul] using mean_adjoint a 1 M

theorem mean_id (a : Finset (Rot E)) :
    (𝔼 X ∈ a, ⟪point X,frame (rotMean a)⟫) = meanScore a := by
  rw [mean_dot,meanScore]
  exact real_inner_self_eq_norm_sq (frame (rotMean a))

theorem mean_initial [Nontrivial E] (h : a.Nonempty) (p : 0 ≤ ε)
    (s : ∀ X ∈ a, ε ≤ tau (op X)) : ε^2 ≤ meanScore a := by
  have q := le_expect h s
  rw [mean_trace] at q
  have j := inner_estimate (frame (rotMean a)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  exact pow_le_pow_left₀ p (q.trans ((le_abs_self _).trans j)) _

end Sketch
end BGT.Gap.Power.Rotations
