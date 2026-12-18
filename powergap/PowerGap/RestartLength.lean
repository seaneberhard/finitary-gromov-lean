/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreIteration

/-! Two separated intervals suffice. The unused interval between them pays for the entire length of the new word, including all squarings. -/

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

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable {r : ℕ}

theorem windows_fit (big : 600001 ≤ t) (l : r < 56740) :
    2*t^r+t^r ≤ t^56740 := by
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (show r+1 ≤ 56740 from l)
  rw [pow_succ'] at k
  exact le_trans (by omega : 2*t^r+t^r ≤ 3*t^r) ((Nat.mul_le_mul_right _ (by omega)).trans k)

theorem restart_length (big : 600001 ≤ t) (q : ℕ) (lower : 4 ≤ r) (early : j < t^r) :
    t^9000001*orbitLength t q j ≤ orbitLength t q (2*t^r) := by
  have a := polynomial_le_tower big (by decide : 9000001 ≤ 10000000) 4 (by decide)
  unfold power tower at a
  have l := Nat.pow_le_pow_right (by omega : 0 < t) lower
  refine (Nat.mul_le_mul_right _ (by exact_mod_cast a : t^9000001 ≤ (2:ℕ)^(t^4))).trans ?_
  unfold orbitLength
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations
