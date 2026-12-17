/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarNorm

/-! Testing a scalar approximation on a harmonic pair. A small first marginal is enough to handle every exceptional range separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap TensorProduct Submodule
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M Z D J K : E →L[ℝ] E} {P : Submodule ℝ E}
  {Y T : E ⊗[ℝ] E} {r : ℕ} {δ β : ℝ}

theorem Scaled.angle (a : Scaled M) (range : ∀ v, Z v ∈ P)
    (dim : 4*finrank ℝ P ≤ finrank ℝ E) :
    2*|⟪vec Z,vec M⟫| ≤ ‖vec Z‖*‖vec M‖ := by
  have root : 2*√(finrank ℝ P:ℝ) ≤ √(finrank ℝ E:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast dim
  have k := (mul_le_mul_of_nonneg_right root (norm_nonneg M)).trans a.hs
  refine (mul_le_mul_of_nonneg_left (rows_test range M) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_left_comm,← mul_assoc 2]
  exact mul_le_mul_of_nonneg_left k (norm_nonneg _)

theorem low_hs (a : Scaled M) (range : ∀ v, Z v ∈ P)
    (dim : 4*finrank ℝ P ≤ finrank ℝ E) (norm : ‖vec (Z+M)‖ ≤ 2) :
    ‖vec Z‖ ≤ 4 := by
  have h := a.angle range dim
  have e := pow_le_pow_left₀ (norm_nonneg _) norm 2
  rw [vec_add,norm_add_sq_real] at e
  nlinarith only [h,e,neg_le_abs ⟪vec Z,vec M⟫,sq_nonneg (‖vec Z‖-‖vec M‖)]

theorem vec_small (h : ‖D‖ ≤ δ) : ‖vec D‖ ≤ √(finrank ℝ E:ℝ)*δ := by
  have p := (norm_nonneg _).trans h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (vec_bound D).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity))

def PairHarmonic (J K : E →L[ℝ] E) (T : E ⊗[ℝ] E) :=
  ∀ a b c d : ℝ, ⟪vec (((a • (1:E →L[ℝ] E) + b • J) + c • K) + d • (J*K)),T⟫ = 0

theorem RankError.pair (m : Scaled M) (a : RankError (mat Y-M) r δ)
    (yn : ‖Y‖ ≤ 1) (tn : ‖T‖ ≤ 1) (kill : ⟪vec M,T⟫ = 0)
    (dim : 4*r ≤ finrank ℝ E) (fit : √(finrank ℝ E:ℝ)*δ ≤ 1) :
    |⟪Y,T⟫| ≤ 4*(√(r:ℝ)*‖mat T‖) + √(finrank ℝ E:ℝ)*δ := by
  obtain ⟨P,Z,k,range,e⟩ := a
  let W := mat Y-M-Z
  have err : ‖vec W‖ ≤ √(finrank ℝ E:ℝ)*δ := vec_small e
  have eq : Y = vec Z + vec M + vec W := by
    rw [show W = mat Y-M-Z by rfl,vec_sub,vec_sub,vec_mat]
    abel
  have h : ‖vec (Z+M)‖ ≤ 2 := by
    rw [vec_add,eq_sub_of_add_eq eq.symm]
    exact (norm_sub_le Y (vec W)).trans ((add_le_add yn (err.trans fit)).trans_eq (by norm_num))
  have z := low_hs m range (by omega) h
  have term : |⟪vec Z,T⟫| ≤ 4*(√(r:ℝ)*‖mat T‖) := by
    have l := rows_test range (mat T)
    rw [vec_mat] at l
    exact l.trans (mul_le_mul z (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by exact_mod_cast k)) (norm_nonneg _)) (by positivity) (by norm_num))
  rw [eq,inner_add_left,inner_add_left,kill,add_zero]
  refine (abs_add_le _ _).trans (add_le_add term ?_)
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) tn).trans err)

theorem Fits.pair (m : ScalarList J K) (a : Fits (mat Y) J K r δ)
    (yn : ‖Y‖ ≤ 1) (tn : ‖T‖ ≤ 1) (kill : PairHarmonic J K T)
    (dim : 4*(8*r) ≤ finrank ℝ E) (fit : √(finrank ℝ E:ℝ)*(4*δ) ≤ 1) :
    |⟪Y,T⟫| ≤ 4*(√(↑(8*r:ℕ):ℝ)*‖mat T‖) + √(finrank ℝ E:ℝ)*(4*δ) := by
  obtain ⟨a,b,c,d,e⟩ := a
  exact e.pair (m.scaled a b c d) yn tn (kill a b c d) dim fit

end BGT.Gap.Power.Rotations
