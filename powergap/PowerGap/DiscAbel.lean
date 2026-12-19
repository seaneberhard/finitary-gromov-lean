/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscParseval

/-! Any majorant for all prefix sums at a phase is valid on the full radial segment. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem poly_succ (n : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    poly (n+1) f z = poly n f z + f n*z^n := sum_range_succ _ _

theorem poly_append (n m : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    poly (n+m) f z = poly n f z + z^n * poly m (fun j => f (n+j)) z := by
  unfold poly
  rw [sum_range_add,mul_sum]
  refine congrArg (_+·) (sum_congr rfl fun i _ => ?_)
  rw [pow_add]
  ring

theorem abel_aux (a : 0 ≤ s) (b : s ≤ 1) {f : ℕ → ℂ}
    (u : ∀ i ≤ n, ‖poly i f z‖ ≤ ε) :
    ‖poly n f (s*z) - (s:ℂ)^n*poly n f z‖ ≤ (1-s^n)*ε := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    have d : 0 ≤ s^n-s^(n+1) := sub_nonneg.mpr (pow_le_pow_of_le_one a b (by omega))
    rw [show poly (n+1) f (s*z) - (s:ℂ)^(n+1)*poly (n+1) f z =
        (poly n f (s*z) - (s:ℂ)^n*poly n f z) +
          (↑(s^n-s^(n+1):ℝ):ℂ)*poly (n+1) f z by
      rw [poly_succ,poly_succ,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_pow,mul_pow]
      ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg d]
    exact (add_le_add (ih fun k hk => u k (by omega))
      (mul_le_mul_of_nonneg_left (u _ le_rfl) d)).trans_eq (by ring)

theorem abel (a : 0 ≤ s) (b : s ≤ 1) {f : ℕ → ℂ}
    (u : ∀ i ≤ n, ‖poly i f z‖ ≤ ε) : ‖poly n f (s*z)‖ ≤ ε := by
  refine (norm_le_norm_sub_add _ ((s:ℂ)^n*poly n f z)).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a]
  exact (add_le_add (abel_aux a b u)
    (mul_le_mul_of_nonneg_left (u _ le_rfl) (by positivity))).trans_eq (by ring)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
