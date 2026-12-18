/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCode

/-! A one-sided symmetric-power bound for spherical codes. The odd moment controls all the large negative inner products simultaneously. -/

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

theorem code_pair (k : ℕ) (p : 0 < θ) (le : a ≤ θ) :
    θ*a^(2*k) + a^(2*k+1) ≤ 2*θ*θ^(2*k) := by
  rw [pow_succ, mul_comm (a^(2*k)),← add_mul]
  rcases le_total a (-θ) with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h])
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)).trans (by positivity)
  · have e : a^(2*k) ≤ θ^(2*k) := by
      rw [pow_mul,pow_mul]
      apply pow_le_pow_left₀ (sq_nonneg _)
      nlinarith only [h,le]
    exact mul_le_mul (by linarith only [le]) e
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (by positivity)

theorem SmallAngles.even_sum [Fintype α] (h : SmallAngles s f θ)
    (b : OrthonormalBasis α ℝ E) (k : ℕ) (p : 0 < θ) (q : θ ≤ 1) :
    θ*(∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫^(2*k)) ≤
      (s.card:ℝ)^2 * (2*θ*θ^(2*k)) + (s.card:ℝ)*2 := by
  classical
  refine (le_add_of_nonneg_right (power_total b s f (2*k+1))).trans ?_
  rw [mul_sum,← sum_add_distrib]
  let c := 2*θ*θ^(2*k)
  refine le_trans (b := ∑ _ ∈ s, ((s.card:ℝ)*c+2)) (sum_le_sum ?_) ?_
  · intro i hi
    rw [mul_sum,← sum_add_distrib]
    have e : ∑ j ∈ s, (c + if i = j then (2:ℝ) else 0) = (s.card:ℝ)*c+2 := by
      simp [sum_add_distrib,hi]
    rw [← e]
    apply sum_le_sum
    intro j hj
    by_cases d : i = j
    · subst j
      rw [ite_eq_left rfl,real_inner_self_eq_norm_sq,h.1 i hi,one_pow,one_pow,one_pow,mul_one]
      exact (by linarith only [q] : θ+1 ≤ 2).trans (le_add_of_nonneg_left (by unfold c; positivity))
    · rw [ite_eq_right d,add_zero]
      exact code_pair k p (h.2 i hi j hj d)
  · rw [sum_const,nsmul_eq_mul]
    unfold c
    exact le_of_eq (by ring)

theorem SmallAngles.symmetric_bound [Fintype α] (h : SmallAngles s f θ)
    (b : OrthonormalBasis α ℝ E) (k : ℕ) (p : 0 < θ) (q : θ ≤ 1)
    (size : 4*(Fintype.card (Sym α k):ℝ)*θ^(2*k) ≤ 1) :
    θ*(s.card:ℝ) ≤ 4*(Fintype.card (Sym α k):ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  have a := mul_le_mul_of_nonneg_left (power_rank b k h.1) p.le
  have bnd := mul_le_mul_of_nonneg_left (h.even_sum b k p q)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Sym α k)))
  have small := mul_le_mul_of_nonneg_left size
    (mul_nonneg p.le (sq_nonneg (s.card:ℝ)))
  have cp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  apply le_of_mul_le_mul_left _ cp
  linarith only [a,bnd,small]

end Sketch
end BGT.Gap.Power.Rotations
