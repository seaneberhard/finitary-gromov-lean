/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RaySeed
public import PowerGap.AscentCost

/-! Repeat the projected step until the desired threshold, using the same set of centers at every step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

variable {A : Type} [Finite A] [DecidableEq (Rot E)] {i h q : ℕ} {big : 6000001 ≤ t}
    {S : Finset A} {R : A → Rot E}

variable {a b c : Finset (Rot E)} {j k n e b₀ r ℓ : ℕ}

theorem ray_start_cost (big : 6000001 ≤ t) (fit : b₀+b₀+3 ≤ 1898799) :
    10^6 * invPower t 1898799 ≤ invPower t (b₀+b₀+1) := by
  rw [show (10:ℝ)^6 = 1000*1000 by norm_num,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (invPower_gain big
    (by omega : b₀+b₀+2 < 1898799) (by norm_num)) (by norm_num : (0:ℝ) ≤ 1000)).trans
      (invPower_gain big (by omega) (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations
