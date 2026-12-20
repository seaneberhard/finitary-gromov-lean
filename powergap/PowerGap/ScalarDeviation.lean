/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GraphDecay

/-! Normalized mean-square distance to the scalar projection controls the error in factoring a product trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 25000000
variable {t n d : ℕ}

variable [Nontrivial E]

theorem ctau_frame (p : ScalarList J K) (X : E →L[ℝ] E) :
    ‖ctau J X‖ ≤ ‖frame X‖ := by
  by_cases zero : ‖ctau J X‖ = 0
  · rw [zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
  have e : ‖frame (scaleMatrix J (ctau J X))‖ = ‖ctau J X‖ := by
    have h := frame_square (scaleMatrix J (ctau J X))
    rw [ctau_conj_mul (scalar_cases p).1,map_smul,smul_eq_mul,tau_one,mul_one] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [← sq,← trace_pairing,← frame_inner]
  exact (real_inner_le_norm (frame (scaleMatrix J (ctau J X))) (frame X)).trans_eq (by rw [e])

omit [Nontrivial E] in
theorem ctau_sub (J X Y : E →L[ℝ] E) :
    ctau J (X-Y) = ctau J X - ctau J Y := by
  apply Complex.ext <;> simp [ctau,mul_sub]

omit [Nontrivial E] in
theorem ctau_scale_product (p : ScalarList J K) (X Y : E →L[ℝ] E) :
    ctau J (scaleMatrix J (ctau J X)*Y) = ctau J X * ctau J Y := by
  rcases (scalar_cases p).1 with h | h
  · subst J
    simp [ctau_zero,scaleMatrix]
  have e := ctau_imaginary h Y
  rw [scaleMatrix,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
  conv_rhs => rw [← Complex.re_add_im (ctau J X),add_mul,mul_assoc,← e]
  apply Complex.ext <;> simp [ctau,mul_add]

def rotTrace (J : E →L[ℝ] E) (V : Rot E) := ctau J (op V)

theorem rotTrace_error (p : ScalarList J K) (U V : Rot E) :
    ‖rotTrace J (U*V) - rotTrace J U * rotTrace J V‖ ≤ ‖frame (deviation J U)‖ := by
  have x := ctau_frame p (deviation J U * op V)
  rw [frame_right] at x
  unfold rotTrace
  rw [map_mul,← ctau_scale_product p,← ctau_sub,← sub_mul]
  exact x

omit [Nontrivial E] in
theorem rotTrace_bound (p : ScalarList J K) (V : Rot E) : ‖rotTrace J V‖ ≤ 1 :=
  ctau_small p (norm_op _)

omit [Nontrivial E] in
theorem rotTrace_inv (p : ScalarList J K) (V : Rot E) :
    rotTrace J V⁻¹ = conj (rotTrace J V) := by
  rw [rotTrace,rotTrace,← ctau_adj (scalar_skew (scalar_cases p).1),counit]
  rfl

omit [Nontrivial E] in
theorem rotTrace_cycle (p : ScalarList J K) (c : Commute J (op U)) (V : Rot E) :
    rotTrace J (U*V) = rotTrace J (V*U) := by
  rw [rotTrace,rotTrace,map_mul,map_mul,ctau_cycle c.eq (scalar_skew (scalar_cases p).1)]

theorem near_multiplicative (p : ScalarList J K) (s : 0 ≤ ε)
    (e : 1-bias J U ≤ ε^2) (V : Rot E) :
    ‖rotTrace J (U*V) - rotTrace J U * rotTrace J V‖ ≤ 2*ε := by
  refine (rotTrace_error p _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [deviation_square p]
  nlinarith only [e,sq_nonneg (bias J U-1),sq_nonneg ε]

def PhaseClose (J : E →L[ℝ] E) (U : Rot E) (ε : ℝ) : Prop :=
  ∀ V, ‖rotTrace J (U*U*V)-rotTrace J (U*U)*rotTrace J V‖ ≤ 6*ε

theorem phase_close (p : ScalarList J K) (s : 0 ≤ ε)
    (e : 1-bias J U ≤ ε^2 ∨ 1-bias J (U*U) ≤ ε^2) : PhaseClose J U ε := by
  intro V
  rcases e with e|e
  · have a := near_multiplicative p s e
    have l := a (U*V)
    rw [← mul_assoc] at l
    have r : ‖rotTrace J U * (rotTrace J (U*V)-rotTrace J U*rotTrace J V)‖ ≤ 2*ε := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (rotTrace_bound p U)).trans (a V)
    have t : ‖(rotTrace J (U*U)-rotTrace J U*rotTrace J U)*rotTrace J V‖ ≤ 2*ε := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (rotTrace_bound p V)).trans (a U)
    rw [mul_sub,← mul_assoc] at r
    rw [sub_mul] at t
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (rotTrace J U * rotTrace J (U*V)) _)
      ((add_le_add l ?_).trans_eq (by ring : 2*ε+4*ε=6*ε))
    rw [norm_sub_rev] at t
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add r t).trans_eq (by ring))
  exact (near_multiplicative p s e _).trans (by linarith)

end Sketch
end BGT.Gap.Power.Rotations
