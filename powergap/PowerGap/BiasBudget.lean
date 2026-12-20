/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BiasLoss

/-! A logarithmic number of commutators suffices. Iterating the exact length map keeps the cost polynomial in t relative to the design length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t i j k : ℕ} {x y c : ℝ}

theorem length_twice {q m n k : ℕ} (a : m+4*q ≤ 2^k*(n+4*q)) :
    2*m+4*q+4*q ≤ 2^(k+1)*(n+4*q) := by
  rw [pow_succ',mul_assoc]
  omega

end Sketch
end BGT.Gap.Power.Rotations
