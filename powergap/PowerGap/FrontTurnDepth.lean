/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnInduction

/-! Choosing the depth so the last commutator reaches the known small ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem turn_depth (big : 120000000 ≤ t) :
    ∃ k : ℕ, (1/2:ℝ)^(2^k) ≤ invPower t 3000000001 ∧
      4^k ≤ t^8 ∧ 16^k ≤ t^16 := by
  let k := Nat.log 2 (t^3)+1
  have p : 0 < t := by omega
  have i : t^3 ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have j : 2^k ≤ t^4 := by
    rw [show k = Nat.log 2 (t^3)+1 by rfl,pow_succ,pow_succ t 3]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity)) (by omega)
  have v : 3000000001 ≤ t^2 := by
    exact le_trans (by decide : 3000000001 ≤ 120000000^2) (Nat.pow_le_pow_left big 2)
  have h := poly_under big (n:=t^3000000001) le_rfl v (by decide : 3 ≤ 3)
  refine ⟨k,?_,?_,?_⟩
  · rw [one_div,inv_pow,invPower,inv_le_inv₀ (by positivity) (power_pos (by omega) _)]
    exact h.trans (by unfold tower; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) i)
  · rw [show (4:ℕ)=2^2 by decide,show (8:ℕ)=4*2 by decide,pow_mul t,← pow_mul,mul_comm 2 k,pow_mul]
    exact Nat.pow_le_pow_left j 2
  change ((2:ℕ)^4)^k ≤ t^(4*4)
  rw [pow_mul t,← pow_mul,mul_comm 4 k,pow_mul]
  exact Nat.pow_le_pow_left j 4

end Front
end BGT.Gap.Power.Rotations
