/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramLists
public import PowerGap.AdaptiveOrder
public import PowerGap.FittedCut
public import PowerGap.WalshPrice

/-! The schedule guarantees the variance criterion and leaves room for the common exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 1200000

variable {t n h : ℕ} {big : 600001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

omit [DecidableEq (Rot E)] in
theorem ranges (big : 600001 ≤ t) {d : ℕ} (y : t^215398 ≤ d) :
    Range (powerLength t d+20) (listOrder t d) (Nat.log t d) := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  have m := powerLength_hi t d
  unfold listOrder powerLength
  constructor <;> omega

omit [DecidableEq (Rot E)] in
theorem space_size (big : 600001 ≤ t) (q : Finset D)
    (h : qᶜ.card ≤ 4*t^199100) : qᶜ.card ≤ t^215340 :=
  h.trans ((Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans
    ((pow_succ' t 199100).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))

omit [DecidableEq (Rot E)] in
theorem discard_rank (big : 600001 ≤ t) {d p w : ℕ}
    (rank : t^215398 ≤ d) (cost : p*t^511 ≤ d) (r : w ≤ 4*t^199100) :
    (p+2*w)*t^508 ≤ d := by
  have a : p*t^509 ≤ d :=
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 509 ≤ 511))).trans cost
  have b : w*t^509 ≤ d := by
    have s := r.trans ((Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans
      (pow_succ' t 199100).symm.le)
    refine (Nat.mul_le_mul_right _ s).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 199101+509 ≤ 215398)).trans rank
  rw [pow_succ,← mul_assoc] at a b
  have u := (Nat.mul_le_mul_left (p*t^508) (show 3 ≤ t by omega)).trans a
  have v := (Nat.mul_le_mul_left (w*t^508) (show 3 ≤ t by omega)).trans b
  rw [add_mul,mul_assoc]
  omega

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
