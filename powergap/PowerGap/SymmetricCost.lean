/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OneSidedCode
public import PowerGap.CodePrice

/-! A binomial estimate turning the rank bound into a logarithmic cost of order dimension times squared angle, up to logarithms. -/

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

theorem weighted_binomial (n k : ℕ) (p : 0 ≤ a) :
    a^k * (n.choose k:ℝ) ≤ Real.exp ((n:ℝ)*a) := by
  rw [Real.exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) n)
  rw [add_pow]
  rcases le_or_gt k n with h|h
  · simpa only [one_pow,mul_one] using
      (single_le_sum (f := fun i => a^i*1^(n-i)*(n.choose i:ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h)))
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]
    exact sum_nonneg fun _ _ => by positivity

theorem small_binomial (n k : ℕ) (two : 2 ≤ k)
    (cheap : 8*(n:ℝ)*θ^2 ≤ (k:ℝ)) :
    4*(n.choose k:ℝ)*θ^(2*k) ≤ 1 := by
  have u := (weighted_binomial n k (by positivity : 0 ≤ 4*θ^2)).trans
    (exp_to_two (by linarith only [cheap] : 2*((n:ℝ)*(4*θ^2)) ≤ (k:ℝ)))
  have l : (4:ℝ) ≤ 2^k :=
    (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) two)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
  rw [mul_one]
  refine le_trans ?_ u
  rw [mul_pow,pow_mul,show (4:ℝ)^k = 2^k*2^k by rw [← mul_pow]; norm_num]
  have v := mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ (2:ℝ)^k*(n.choose k:ℝ)*(θ^2)^k)
  linarith only [v]

theorem SmallAngles.short_price [FiniteDimensional ℝ E] (h : SmallAngles s f θ)
    (p : 0 < θ) (q : θ ≤ 1) (k : ℕ) (two : 2 ≤ k)
    (cheap : 8*((finrank ℝ E + k - 1:ℕ):ℝ)*θ^2 ≤ (k:ℝ)) :
    θ*(s.card:ℝ) ≤ 4*((finrank ℝ E + k - 1:ℕ).choose k:ℝ) := by
  have a := h.symmetric_bound (stdOrthonormalBasis ℝ E) k p q
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at a
  exact a (small_binomial _ _ two cheap)

end Sketch
end BGT.Gap.Power.Rotations
