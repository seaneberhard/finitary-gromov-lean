/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnCancel

/-! On every phase the scalar signal lies in a half-plane and its nonlinear remainder can be removed at linear cost. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {H ε₀ : ℝ}

theorem real_half (cap : ‖z‖ ≤ H) (p : 0 ≤ ε₀) (tiny : (2*H+1)*ε₀ ≤ 1)
    (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ ε₀) :
    -1 ≤ z.re := by
  have a := (norm_sub_norm_le z (w*(1+z))).trans ((norm_sub_rev _ _).le.trans e)
  have l : ‖w*(1+z)‖ ≤ ‖1+z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) b
  have g : ‖z‖-‖1+z‖ ≤ ε₀ := by linarith only [l,a]
  have u : ‖z‖+‖1+z‖ ≤ 2*H+1 := by
    have v := norm_add_le (1:ℂ) z
    rw [norm_one] at v
    linarith only [v,cap]
  have r := mul_le_mul g u (by positivity) p
  have j : ‖1+z‖^2 = 1+2*z.re+‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    ring
  linarith only [r,tiny,j]

theorem jump_diff (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ 1) (h : ℕ) :
    ‖z-z*w^h‖ ≤ 2*(h:ℝ) := by
  have a : ‖z-z*w‖ ≤ 2 := by
    rw [show z-z*w = w-(w*(1+z)-z) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add b e).trans_eq (by norm_num))
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show z-z*w^(h+1) = z-z*w^h+(z-z*w)*w^h by rw [pow_succ];ring]
    refine (norm_add_le _ _).trans ((add_le_add ih ?_).trans_eq
      (show 2*(h:ℝ)+2 = 2*((h+1:ℕ):ℝ) by push_cast; ring))
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b)).trans a

theorem jump_small (a : ‖z‖ ≤ 1/36) (b : ‖w‖ ≤ 1)
    (e : ‖w*(1+z)-z‖ ≤ 1/4) : ‖w‖ ≤ 1/2 := by
  have u : ‖w*z‖ ≤ ‖z‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) b
  have k := norm_add_le (w*(1+z)-z) (z-w*z)
  rw [show w*(1+z)-z+(z-w*z) = w by ring] at k
  linarith only [k,u,e,a,norm_sub_le z (w*z)]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
