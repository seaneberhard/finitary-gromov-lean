/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LateIndex

/-! Convert a bound for the remaining number of steps into a lower bound on the tracking error at the selected block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {t u r i j l k a b m e d p : ℕ}

set_option exponentiation.threshold 25000000

theorem geometric_floor (cost : (m-k+2)*a ≤ b) (le : k ≤ m) :
    2 ≤ (↑(2^b:ℕ):ℝ)*(3*((2:ℝ)^a)^k / ((2:ℝ)^a)^(m+2)) := by
  let z := (2:ℝ)^a
  have p : 0 < z := by unfold z; positivity
  have h : z^(m-k+2) ≤ (↑(2^b:ℕ):ℝ) := by
    unfold z
    rw [← pow_mul,mul_comm a,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3*z^k/z^(m+2)))
  rw [← mul_div_assoc,mul_left_comm,← pow_add,show m-k+2+k=m+2 by omega,
    mul_div_cancel_right₀ _ (by positivity)]
  norm_num

theorem stage_floor (hi : lateIndex (u^d) (t^d) (u^a) ≤ k) (endpt : k*u^a < u^d)
    (x : AtScale t r i u) (big : 4 ≤ t) (lo : e ≤ a) (up : a ≤ d)
    (ok : e ≤ r) (sm : i < j) (fit : j+1 ≤ d-a) (cost : d-a+e+1 ≤ b) :
    2 ≤ (↑(2^(t^b):ℕ):ℝ)*
      (3*((2:ℝ)^(u^e))^k / ((2:ℝ)^(u^e))^(u^(d-a)+2)) := by
  have h := depth_cost hi x big lo up ok sm fit
  refine geometric_floor (h.trans (Nat.pow_le_pow_right (by omega) cost)) ?_
  exact (index_bound (by rw [← pow_add,Nat.sub_add_cancel up]) endpt).le

end Sketch
end BGT.Gap.Power.Rotations
