/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Peel
public import PowerGap.FlatPair

/-! An almost scalar harmonic matrix must put a positive fraction of its energy on any output cut with flat complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 25000000

theorem RankError.first_weight (m : Scaled M) (a : RankError (mat Y-M) r δ)
    (yn : ‖Y‖ = 1) (kill : ⟪vec M,Y⟫ = 0)
    (dim : 1024*r ≤ finrank ℝ E) (fit : √(finrank ℝ E:ℝ)*δ ≤ 1/4)
    (flat : √(finrank ℝ E:ℝ)*‖mat (firstOp Pᗮ.starProjection Y)‖ ≤ 3/2) :
    1/8 ≤ ‖firstOp P.starProjection Y‖ := by
  obtain ⟨B,Z,k,range,e⟩ := a
  let W := mat Y-M-Z
  have err : ‖vec W‖ ≤ 1/4 := (vec_small e).trans fit
  have eq : Y = vec Z + vec M + vec W := by
    rw [show W = mat Y-M-Z by rfl,vec_sub,vec_sub,vec_mat]
    abel
  have h : ‖vec (Z+M)‖ ≤ 2 := by
    rw [vec_add,eq_sub_of_add_eq eq.symm]
    exact (norm_sub_le Y (vec W)).trans (by linarith only [yn,err])
  have z := low_hs m range (by omega) h
  have root : 32*√(finrank ℝ B:ℝ) ≤ √(finrank ℝ E:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast (show 1024*finrank ℝ B ≤ finrank ℝ E by omega)
  have u := rows_test range (mat (firstOp Pᗮ.starProjection Y))
  rw [vec_mat] at u
  have v := mul_le_mul_of_nonneg_right root (norm_nonneg (mat (firstOp Pᗮ.starProjection Y)))
  have low := u.trans (mul_le_mul_of_nonneg_right z (by positivity))
  have high := (real_inner_le_norm (vec Z) (firstOp P.starProjection Y)).trans
    (mul_le_mul_of_nonneg_right z (norm_nonneg _))
  have rem := (real_inner_le_norm (vec W) Y).trans (mul_le_mul_of_nonneg_right err (norm_nonneg _))
  have test : ⟪vec Z + vec M + vec W,Y⟫ = 1 := by
    have q : ⟪Y,Y⟫ = 1 := (real_inner_self_eq_norm_sq Y).trans (by rw [yn,one_pow])
    exact (congrArg (fun X => ⟪X,Y⟫) eq.symm).trans q
  rw [inner_add_left,inner_add_left,kill] at test
  have w := (le_abs_self _).trans low
  rw [first_orth,inner_sub_right] at w
  rw [first_orth] at v flat
  rw [yn] at rem
  linarith only [test,high,w,rem,v,flat]

theorem weight_transfer (y : ‖Y‖ = 1) (p : 1/8 ≤ ‖firstOp P.starProjection Y‖)
    (e : ‖firstOp Qᗮ.starProjection (firstOp P.starProjection Y)‖ ≤ 1/1024) :
    1/16 ≤ ‖firstOp Q.starProjection Y‖ := by
  let Z := firstOp P.starProjection Y
  have z := norm_nonneg Z
  have eq : ‖Z‖^2 = ⟪Y,Z⟫ := by
    have f : firstOp P.starProjection Z = Z := by
      unfold Z
      rw [← first_mul,show P.starProjection*P.starProjection=P.starProjection from
        by ext x; exact starProjection_eq_self_iff.mpr (P.orthogonalProjectionOnto x).prop]
    rw [← real_inner_self_eq_norm_sq]
    exact (first_move P Y Z).trans (congrArg _ f)
  have a := real_inner_le_norm (firstOp Q.starProjection Y) Z
  rw [first_move] at a
  have b := real_inner_le_norm Y (firstOp Qᗮ.starProjection Z)
  rw [y,one_mul] at b
  replace b := b.trans e
  rw [first_orth,inner_sub_right,← eq] at b
  exact le_of_not_gt fun bad => by
    have h : 1/8 ≤ ‖Z‖ := p
    nlinarith only [h,a,b,mul_lt_mul_of_pos_right bad (by linarith only [h] : 0 < ‖Z‖)]

end Sketch
end BGT.Gap.Power.Rotations
