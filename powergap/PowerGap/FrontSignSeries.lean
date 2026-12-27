/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFlatMove

/-! Separate the first two levels of the variance and sum the geometric remainder. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


def levelCost (a b z : ℝ) (k : ℕ) :=
  if k = 0 then 0 else if k = 1 then a*b else if k = 2 then a^2*z else a^k

theorem level_nonneg (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ μ) (k : ℕ) :
    0 ≤ levelCost a b μ k := by
  unfold levelCost
  split_ifs <;> positivity

theorem level_series (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ μ) (s : (n:ℝ)*a ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • levelCost a b μ k ≤
      (n:ℝ)*a*b+((n:ℝ)*a)^2*μ+2*((n:ℝ)*a)^3 := by
  have e (k : ℕ) (_ : k ∈ range n) :
      n.choose (k+1+1+1) • levelCost a b μ (k+1+1+1) ≤
        ((n:ℝ)*a)^3*((n:ℝ)*a)^k := by
    rw [nsmul_eq_mul,show levelCost a b μ (k+1+1+1) = a^(k+1+1+1) by
      unfold levelCost; rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)],
      ← pow_add,show 3+k = k+1+1+1 by omega,mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
  have w := sum_le_sum e
  rw [← mul_sum] at w
  have l := w.trans (mul_le_mul_of_nonneg_left (partial_bound _ (by positivity) s)
    (by positivity))
  have c : n.choose 2 • levelCost a b μ 2 ≤ ((n:ℝ)*a)^2*μ := by
    rw [nsmul_eq_mul,show levelCost a b μ 2 = a^2*μ by simp [levelCost],mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (sq_nonneg _)) r
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n+1 ≤ n+1+1+1))
    (fun k _ _ => by rw [nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (level_nonneg p q r k))).trans ?_
  rw [sum_range_succ',sum_range_succ',sum_range_succ',
    show levelCost a b μ 0 = 0 by simp [levelCost],smul_zero,add_zero,
    show levelCost a b μ (0+1) = a*b by simp [levelCost],
    show n.choose (0+1) = n by simp]
  simp only [nsmul_eq_mul,Nat.reduceAdd] at l c ⊢
  linarith only [l,c]

end Front
end BGT.Gap.Power.Rotations
