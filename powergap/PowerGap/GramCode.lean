/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SymmetricCode

/-! A trace argument for the even moments of Gram matrices. The odd moments are nonnegative after summation over all ordered pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}

variable [Fintype α]

theorem gram_swap (v : I → α → ℝ) (s : Finset I) :
    ∑ i ∈ s, ∑ j ∈ s, (∑ a, v i a*v j a)^2 =
      ∑ a, ∑ b, (∑ i ∈ s, v i a*v i b)^2 := by
  simp_rw [sq,sum_mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_rank (v : I → α → ℝ) (s : Finset I)
    (h : ∀ i ∈ s, ∑ a, v i a*v i a = 1) :
    (s.card:ℝ)^2 ≤ (Fintype.card α:ℝ)*∑ i ∈ s, ∑ j ∈ s, (∑ a, v i a*v j a)^2 := by
  rw [gram_swap]
  let w (a : α) := ∑ i ∈ s, v i a*v i a
  have y : ∑ a, w a = (s.card:ℝ) := by
    unfold w
    rw [sum_comm,sum_congr rfl h]
    simp
  have e := sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1:ℝ)) w
  simp only [one_mul,y,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  refine e.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  exact fun a _ => single_le_sum (f := fun b => (∑ i ∈ s, v i a*v i b)^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)

theorem gram_total (v : I → α → ℝ) (s : Finset I) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ a, v i a*v j a := by
  conv_rhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro a _
  simp_rw [← mul_sum,← sum_mul]
  exact mul_self_nonneg _

theorem power_total (b : OrthonormalBasis α ℝ E) (s : Finset I) (f : I → E) (k : ℕ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫^k := by
  simp_rw [← powers_dot b]
  exact gram_total (fun i => powers b (f i)) s

theorem power_rank (b : OrthonormalBasis α ℝ E) (k : ℕ)
    (h : ∀ i ∈ s, ‖f i‖ = 1) :
    (s.card:ℝ)^2 ≤ (Fintype.card (Sym α k):ℝ)*∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫^(2*k) := by
  have r := gram_rank (fun i => (powers b (f i) : Sym α k → ℝ)) s (by
    intro i hi
    rw [powers_dot,real_inner_self_eq_norm_sq,h i hi,one_pow,one_pow])
  simpa only [powers_dot,← pow_mul,mul_comm k 2] using r

end Sketch
end BGT.Gap.Power.Rotations
