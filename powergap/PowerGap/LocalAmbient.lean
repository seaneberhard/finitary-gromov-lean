/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkVolume
public import PowerGap.LocalExponent

/-! An alphabet at inverse polynomial separation contains at most exponentially many words in a cubic dimension allowance. -/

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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


variable {t : ℕ} {S : Finset (Rot E)}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)] in
theorem ambient_volume (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^14800000)
    (dim : finrank ℝ E ≤ n) (sep : UDSeparated S (invPower n 5)) :
    S.card ≤ 2^(n^3) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have p := invPower_pos large 6
  have z : n^(4+3) ≤ 2^n := (local_power_size big hi (by decide : 4+3 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)).trans lo))
  have cost : invPower n 6 + invPower n 6 ≤ invPower n 5 := by
    rw [← two_mul]
    exact invPower_gain large (by decide) (by norm_num)
  have a := ball_count S op p (local_size (k := 4) large z)
    (fun _ _ => norm_op _) (fun X x Y y e => cost.trans (sep _ x _ y e).le)
  rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).finrank_eq,
    finrank_linearMap] at a
  exact a.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left n (Nat.mul_le_mul dim dim)).trans_eq (by ring)))

end Sketch
end BGT.Gap.Power.Rotations
