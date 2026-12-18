/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectionMean

/-! An averaging step drops the remaining squared norm by a factor z. Only short words are used. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

theorem retention_rate {x y k w d z : ℝ} {i : ℕ} (p : 0 < d) (q : 1 ≤ z)
    (xp : 0 ≤ x) (item : 4*k*z ≤ d)
    (fee : 4*z^(i+1) ≤ w) (size : x*z^i ≤ d)
    (cost : y*w*d ≤ k*w*x+d*x+d^2) :
    y*z^(i+1) ≤ d := by
  have zp := zero_lt_one.trans_le q
  have wp := (by positivity : 0 < 4*z^(i+1)).trans_le fee
  have xd := (le_mul_of_one_le_right xp (one_le_pow₀ q)).trans size
  have a := mul_le_mul item size (by positivity) p.le
  have b := mul_le_mul_of_nonneg_right fee (sq_nonneg d)
  have c := mul_le_mul_of_nonneg_right xd (by positivity : 0 ≤ d*z^(i+1))
  apply le_of_mul_le_mul_right _ (mul_pos wp p)
  rw [pow_succ] at b c ⊢
  have m := mul_le_mul_of_nonneg_right cost (pow_nonneg zp.le (i+1))
  rw [pow_succ] at m
  linarith only [m,b,c,mul_le_mul_of_nonneg_right a wp.le,mul_nonneg wp.le (sq_nonneg d)]

omit [FiniteDimensional ℝ E] in
theorem short_min [DecidableEq (Rot E)] {m : ℕ} (one : 1 ∈ A)
    (h : law.Short A m) (f : Rot E → ℝ) : ∃ U ∈ A^m, f U ≤ law.mean f := by
  have ne : law.atoms.Nonempty := by
    by_contra! e
    have u := law.total
    simp [e] at u
  obtain ⟨x,a,b⟩ := exists_min_image law.atoms (fun y => f y.2) ne
  obtain ⟨l,s⟩ := mem_marks.mp (h a)
  refine ⟨x.2,pow_subset_pow_right one l s,?_⟩
  conv_lhs => rw [← law.mean_const (f x.2)]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (b y hy) (law.pos y hy)

end Sketch
end BGT.Gap.Power.Rotations
