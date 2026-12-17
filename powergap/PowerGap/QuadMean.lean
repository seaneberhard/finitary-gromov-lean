/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramMean

/-! Variance of an arbitrary finite linear combination. A nonnegative symmetric kernel is bounded by its maximum row sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {Ω X Y E : Type} [Fintype X] [Fintype Y] [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def quad (K : X → X → ℝ) (v : X → E) :=
  ∑ x, ∑ y, K x y * ⟪v x,v y⟫

def mix (g : X → ℝ) (v : X → E) := ∑ x, g x • v x

theorem mix_sq (g : X → ℝ) (v : X → E) :
    ‖mix g v‖^2 = quad (fun x y => g x*g y) v := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [mix,quad,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [real_inner_comm (v y)]

theorem mix_sub (g h : X → ℝ) (v : X → E) :
    mix g v - mix h v = mix (fun x => g x-h x) v := by
  simp only [mix,sub_smul,sum_sub_distrib]

theorem mix_variance [Nonempty Ω] (g : Ω → X → ℝ) (h : X → ℝ) (v : X → E)
    (mean : ∀ x, (univ.expect fun u => g u x) = h x) :
    (univ.expect fun u => ‖mix (g u) v - mix h v‖^2) =
      quad (fun x y => (univ.expect fun u => g u x*g u y) - h x*h y) v := by
  simp only [mix_sub,mix_sq,quad,expect_sum_comm,← expect_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [sub_mul,mul_sub,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,mean]
  ring

structure KernelBound (K : X → X → ℝ) (b : ℝ) : Prop where
  symm : ∀ x y, K x y = K y x
  pos : ∀ x y, 0 ≤ K x y
  total : ∀ x, ∑ y, K x y ≤ b

theorem KernelBound.control {K : X → X → ℝ} {b : ℝ} (p : KernelBound K b)
    (v : X → E) : quad K v ≤ b * ∑ x, ‖v x‖^2 := by
  let R := fun x y => K x y * ‖v x‖^2
  have one : ∑ x, ∑ y, R x y ≤ b * ∑ x, ‖v x‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold R
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (p.total x) (sq_nonneg _)
  have both : 2*quad K v ≤ ∑ x, ∑ y, (R x y+R y x) := by
    simp only [quad,mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold R
    rw [p.symm y x,← mul_add,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (p.pos x y)
    linarith only [norm_sub_sq_real (v x) (v y),sq_nonneg ‖v x-v y‖]
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun x y => R y x)] at both
  linarith only [one,both]

theorem quad_sum {J : Type} (s : Finset J) (f : J → X → X → ℝ) (v : X → E) :
    quad (fun x y => ∑ i ∈ s, f i x y) v = ∑ i ∈ s, quad (f i) v := by
  simp only [quad,sum_mul]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun x _ => sum_comm

end Sketch
end BGT.Gap.Power.Rotations
