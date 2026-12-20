/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StepAmplify
public import PowerGap.CoarseLetters

/-! Successive short signed products give an alphabet at the required separation. -/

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
variable {t : ℕ} {big : 2400001 ≤ t}
set_option exponentiation.threshold 4800000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem stair_letters (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (j : ℕ) :
    ∃ f ⊆ (relatives S R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^801310) < f.card := by
  let := Ready.nontrivial p
  obtain ⟨e,sc⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  let x := max 1200 ((e-801496)/2+10)
  have l := sc.lo
  have h := sc.hi
  have low : 1200 ≤ x := by unfold x; omega
  have high : x ≤ 199550 := by unfold x; omega
  have u : 2*(invPower t x)^2 ≤ invPower t (e+1-801490) := by
    rw [sq,invPower_mul]
    exact invPower_gain big (by unfold x; omega) (by norm_num)
  obtain ⟨s,ss,large,far⟩ := Ready.scaled_packing (u := e+1-801490)
    (sc.upto.trans (Nat.pow_le_pow_right (by omega) (by omega))) p (invPower_pos big _) u
  exact step_amplify p d low (by omega) rfl
    (all_scales p d sc.lower (by rw [sc.split_eq]; unfold x Rotations.splitAt; split <;> omega)) ss far large j

end Sampling
end Sketch
end BGT.Gap.Power.Rotations
