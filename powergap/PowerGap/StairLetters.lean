/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StairPacking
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
variable {t : ℕ} {big : 600001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem stair_letters (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (j : ℕ) :
    ∃ f ⊆ (relatives S R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^211310) < f.card := by
  let := Ready.nontrivial p
  obtain ⟨e,sc⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  let x := max 800 ((e-211497)/2+200)
  have l := sc.lo
  have h := sc.hi
  have low : 800 ≤ x := by unfold x; omega
  have high : x ≤ 44550 := by unfold x; omega
  have u : 2*(invPower t x)^2 ≤ invPower t (e+1-211490) := by
    rw [sq,invPower_mul]
    exact invPower_gain big (by unfold x; omega) (by norm_num)
  obtain ⟨s,ss,large,far⟩ := Ready.scaled_packing (u := e+1-211490)
    (sc.upto.trans (Nat.pow_le_pow_right (by omega) (by omega))) p (invPower_pos big _) u
  exact short_amplify big low (by omega) finrank_pos (Ready.has_one p)
    (relatives_inv _ _) Subset.rfl (fun _ => atom_word p d)
    (all_scales p d sc.lower (by unfold x; omega)) ss far
    (((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (finrank ℝ E)
      (Nat.pow_le_pow_right (by omega : 0 < t)
        (by decide : 211310+180 ≤ 211496)))).trans_lt large)) j

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
