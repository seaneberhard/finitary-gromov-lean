/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalRates

/-! The logarithmic auxiliary parameter absorbs a fixed number of cover reductions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

variable {u v : ℕ}

theorem log_lower_slope (high : 64 ≤ k) :
    14800000*(k+1)+1 ≤ 2^k := by
  induction k,high using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ]
    omega

theorem local_log_small (high : 2^64 ≤ t) :
    t^14800000 ≤ 2^(t-1) := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have p := log_lower_slope a
  have w := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le _).trans ?_
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem choose_local_log (high : 2^k ≤ u) (large : 2^64 ≤ k) :
    ∃ t : ℕ, 6000001 ≤ t ∧ t^14800000 ≤ u ∧ u ≤ 2^t := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have e := local_log_small (show 2^64 ≤ Nat.log 2 u+1 by omega)
  rw [Nat.add_sub_cancel] at e
  exact ⟨Nat.log 2 u+1,by omega,e.trans (Nat.pow_log_le_self 2
    (show u ≠ 0 from (lt_of_lt_of_le (by positivity) high).ne')),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le⟩

end Sketch
end BGT.Gap.Power.Rotations
