/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreIteration

/-! Even with a full interval between successive choices the index range suffices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable {r : ℕ}

theorem windows_fit (big : 6000001 ≤ t) (l : r < 1164650) :
    0+(2*733924+1)*t^r ≤ t^1164650 := by
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (show r+1 ≤ 1164650 from l)
  rw [pow_succ'] at k
  rw [zero_add]
  exact (Nat.mul_le_mul_right _ (by omega)).trans k

theorem restart_length (big : 6000001 ≤ t) (q : ℕ) (lower : 4 ≤ r) {z : ℕ}
    (early : j < z+t^r) :
    t^21186001*orbitLength t q j ≤ orbitLength t q (z+2*t^r) := by
  have u := polynomial_le_tower big (by decide : 10000000 ≤ 10000000) 3 (by decide)
  have a : power t 21186001 ≤ tower t 4 := by
    refine (power_mono big (by decide : 21186001 ≤ 10000000+10000000+10000000)).trans ?_
    rw [← power_mul,← power_mul,← sq,← pow_succ]
    exact (pow_le_pow_left₀ (power_pos big _).le u _).trans (tower_raise big (by decide) (by omega))
  unfold power tower at a
  have l := Nat.pow_le_pow_right (by omega : 0 < t) lower
  refine (Nat.mul_le_mul_right _ (by exact_mod_cast a : t^21186001 ≤ (2:ℕ)^(t^4))).trans ?_
  unfold orbitLength
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations
