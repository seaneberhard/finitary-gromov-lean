/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StairShell

/-! Lengths of successive blocks of words in the packing argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

def stairLength (t q j : ℕ) := t^(742001+j*371001)*(q+1)

theorem stair_le (big : 6000001 ≤ t) (q j : ℕ) :
    1 ≤ stairLength t q j :=
  Nat.mul_pos (pow_pos (by omega : 0 < t) _) (by omega)

theorem stair_length (big : 6000001 ≤ t) (q j : ℕ) :
    (coarseBlock t q+coarseBlock t q)*stairLength t 1 j ≤ stairLength t q (j+1) := by
  have a : (4*q+1+(4*q+1))*(1+1) ≤ t*(q+1) := by
    have f := Nat.mul_le_mul_right (q+1) (by omega : 16 ≤ t)
    omega
  unfold coarseBlock stairLength
  rw [show 742001+(j+1)*371001=742001+j*371001+371000+1 by omega,
    pow_succ t (742001+j*371001+371000),pow_add t (742001+j*371001) 371000]
  calc
    _ = (t^(742001+j*371001)*t^371000)*((4*q+1+(4*q+1))*(1+1)) := by ring
    _ ≤ _ := by rw [mul_assoc (t^(742001+j*371001)*t^371000) t]; exact Nat.mul_le_mul_left _ a

omit [DecidableEq (Rot E)] in
theorem stair_terminal {u : ℕ} (big : 6000001 ≤ t) (small : u ≤ 371000)
    (low : invPower t u ≤ ρ) (high : ρ < invPower t 100)
    (mix : Mixes law (invPower t (u+u))) (q : ℕ) :
    Feasible law q (stairLength t q 0) ρ (invPower t 100) := by
  obtain ⟨r,l,w,s,p,a,b,c,g⟩ := (regular_shell big small low high mix).length
  refine ⟨r,l,w,s,p,a,b,c,le_trans ?_ (Nat.mul_le_mul_right (q+1) g)⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
