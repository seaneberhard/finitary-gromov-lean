/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedDiagonal

/-! A large real trace away from the scalar case forces many separated real eigenvalues of the symmetric part. -/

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

variable [Nontrivial E]

theorem mixed_peak {z : ℂ} {v u : ℝ} (h : ‖z‖ ≤ 1) (p : 0 < u) (lo : u ≤ v)
    (e : v^2 = (1+z.re)/2)
    (test : ‖z‖ ≤ 1/100 ∨ 1-‖z‖ ≤ u^2/4) :
    v/3 ≤ ‖(1+z)/2‖ := by
  rcases test with a|a
  · have w : v ≤ 1 := by nlinarith only [e,h,Complex.re_le_norm z]
    rw [norm_div]
    norm_num
    linarith only [w,a,show (1:ℝ) ≤ ‖1+z‖+‖z‖ by simpa using norm_sub_le (1+z) z]
  have b : ‖(1+z)/2‖^2 = v^2 - (1-‖z‖^2)/4 := by
    rw [norm_div,div_pow,e]
    norm_num
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith only [b,a,h,lo,p,mul_le_mul_of_nonneg_right lo p.le,sq_nonneg (v-u),
    sq_nonneg (1-‖z‖)]

theorem cosine_mixed_lower (p : ScalarList J K) (V : Rot E) (c : ℝ) :
    dR E * (‖(1+rotTrace J (V*V))/2‖ - |c| * bias J V) ≤
       ∑ i, |angleValues V i-c| := by
  have e (i) : (cosOp V-c • (1 : E →L[ℝ] E)) (angleBasis V i) =
      (angleValues V i-c) • angleBasis V i := by
    rw [sub_apply,(angle_diag V).eval,smul_apply,sub_smul]
    rfl
  apply le_trans _ (mixed_diagonal p V e)
  rw [ctau_mul_cos p]
  apply mul_le_mul_of_nonneg_left _ (dR_nonneg E)
  have u := norm_sub_norm_le ((1+rotTrace J (V*V))/2) (c*rotTrace J V)
  rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs] at u

theorem cosine_second (V : Rot E) :
    |tau (op V)|^2 ≤ (1+tau (op (V*V)))/2 := by
  let z := angleValues V
  have d := dR_pos (E := E)
  have y : ∑ i, z i = dR E * tau (op V) := by
    rw [← cosOp_trace V,tau_eq,mul_inv_cancel_left₀ d.ne',realTr_basis (angleBasis V)]
    refine sum_congr rfl fun i _ => ?_
    rw [(angle_diag V).eval,real_inner_smul_left,real_inner_self_eq_norm_sq,
      (angleBasis V).orthonormal.norm_eq_one,one_pow,mul_one]
  have e := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,y] at e
  unfold z at e
  rw [cosine_square_mean,mul_pow] at e
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos d)
  unfold dR at *
  linarith only [e]

end Sketch
end BGT.Gap.Power.Rotations
