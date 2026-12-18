/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianMatrix

/-! Second and fourth moments of sign correlations via one coordinate flip. The resulting formula also covers the one-coordinate case. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {D : Type} [Fintype D] [DecidableEq D]
  (u v : D → Bool)

def dotSign (u v : D → Bool) := ∑ i, signAt u i*signAt v i

omit [Fintype D] [DecidableEq D] in
theorem sign_product (i : D) :
    signAt u i*signAt v i = 1 ∨ signAt u i*signAt v i = -1 := by
  unfold signAt
  split <;> split <;> norm_num

theorem dot_flip (i : D) :
    dotSign u (flipAt i v) = dotSign u v-2*(signAt u i*signAt v i) := by
  have h (j : D) : signAt u j*signAt (flipAt i v) j =
      signAt u j*signAt v j-(if i = j then 2*(signAt u i*signAt v i) else 0) := by
    by_cases q : i = j
    · subst j
      rw [sign_flip,ite_eq_left rfl]
      ring
    rw [sign_stay _ q,ite_eq_right q,sub_zero]
  simp only [dotSign,h,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]

theorem signed_first (i : D) :
    (univ.expect fun v => (signAt u i*signAt v i)*dotSign u v) = 1 := by
  have a := mean_odd i (fun v => (signAt u i*signAt v i)*dotSign u v-1) (by
    intro w
    rw [dot_flip,sign_flip,mul_neg]
    rcases sign_product u w i with h|h <;> rw [h] <;> ring)
  rwa [expect_sub_distrib,Fintype.expect_const,sub_eq_zero] at a

theorem signed_third (i : D) :
    (univ.expect fun v => (signAt u i*signAt v i)*dotSign u v^3) =
      3*(univ.expect fun v => dotSign u v^2)-2 := by
  have a := mean_odd i (fun v => (signAt u i*signAt v i)*dotSign u v^3-(3*dotSign u v^2-2)) (by
    intro w
    rw [dot_flip,sign_flip,mul_neg]
    rcases sign_product u w i with h|h <;> rw [h] <;> ring)
  rwa [expect_sub_distrib,expect_sub_distrib,Fintype.expect_const,← mul_expect,sub_eq_zero] at a

theorem sign_second :
    (univ.expect fun v => dotSign u v^2) = (Fintype.card D:ℝ) := by
  have h (v) : dotSign u v^2 = ∑ i, (signAt u i*signAt v i)*dotSign u v := by
    rw [← Finset.sum_mul,sq]
    rfl
  simp only [h,expect_sum_comm,signed_first,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem sign_fourth :
    (univ.expect fun v => dotSign u v^4) = (Fintype.card D:ℝ)*(3*(Fintype.card D:ℝ)-2) := by
  have h (v) : dotSign u v^4 = ∑ i, (signAt u i*signAt v i)*dotSign u v^3 := by
    rw [← Finset.sum_mul,pow_succ']
    rfl
  simp only [h,expect_sum_comm,signed_third,sign_second,sum_const,card_univ,nsmul_eq_mul]

end Sketch
end BGT.Gap.Power.Rotations
