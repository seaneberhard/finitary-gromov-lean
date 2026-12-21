/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFitCount

/-! Choose a logarithmic parameter for the finer separation and fit the subsequent transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 90000000
variable {u t k : ℕ}

theorem terminal_slope (high : 64 ≤ k) :
    13900000*(k+2)+1 ≤ 2^k := by
  induction k,high using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [pow_succ]
    omega

theorem terminal_log_bound (high : 2^64 ≤ t) :
    (2*t)^13900000 ≤ 2^(t-1) := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have p := terminal_slope a
  have w := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le) _).trans ?_
  rw [← pow_succ',← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem terminal_log (high : 2^k ≤ u) (large : 2^64 ≤ k) :
    ∃ t : ℕ, 6000001 ≤ t ∧ t^13900000 ≤ u ∧ u^2 ≤ 2^t := by
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) high
  have e := terminal_log_bound (show 2^64 ≤ Nat.log 2 u+1 by omega)
  rw [Nat.add_sub_cancel] at e
  refine ⟨2*(Nat.log 2 u+1),by omega,e.trans (Nat.pow_log_le_self 2
    (show u ≠ 0 from (lt_of_lt_of_le (by positivity) high).ne')),?_⟩
  rw [mul_comm 2,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le 2

theorem terminal_long (big : 6000001 ≤ t) (lo : t^13900000 ≤ u) (hi : u^2 ≤ 2^t) :
    u^887800+t^7 ≤ 2^(t^2) ∧
    (2^(u^887300)+2^(u^887300))*(2^(t^8)+2^(t^8)) ≤ 2^(u^887500) := by
  have tp : 0 < t := by omega
  have up : 6 ≤ u := (show 6 ≤ t by omega).trans
    ((Nat.le_self_pow (by decide) t).trans lo)
  have c : t^8 ≤ u^887300 := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 13900000)).trans
    (lo.trans (Nat.le_self_pow (by decide) _))
  have d : 1 ≤ u^887300 := one_le_pow₀ (by omega)
  constructor
  · have f := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 8)).trans c
    have g := (Nat.pow_le_pow_right (by omega : 0 < u)
      (by decide : 887300 ≤ 887800))
    have h := Nat.mul_le_mul_right (u^887800) (show 2 ≤ u by omega)
    refine (show u^887800+t^7 ≤ u*u^887800 by omega).trans ?_
    rw [← pow_succ']
    have a := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [← pow_mul,sq t]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  rw [← two_mul,← two_mul,← pow_succ',← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have v := Nat.mul_le_mul_right (u^887300) up
  refine (show u^887300+1+(t^8+1) ≤ u*u^887300 by omega).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Sketch
end BGT.Gap.Power.Rotations
