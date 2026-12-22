/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalNumbers

/-! Uniform cost estimates for powers of the dimension bound and a list of probes. -/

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

theorem local_power_size (big : 6000001 ≤ t) (dim : n ≤ (2^t)^14350000) (small : k ≤ 6130) :
    n^k ≤ 2^(t^3) := by
  refine (Nat.pow_le_pow_left dim k).trans ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show t^3 = t*t^2 by ring]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 14350000 small).trans
    (le_trans (by decide : 14350000*6130 ≤ 6000001^2) (Nat.pow_le_pow_left big 2)))

theorem local_cost_gain (big : 6000001 ≤ t) (large : 6000001 ≤ n) (dim : n ≤ (2^t)^14350000) :
    (3/4:ℝ)^(t^4) ≤ invPower n 2020 := by
  have s : 3*t^3 ≤ t^4 := (Nat.mul_le_mul_right (t^3) (by omega : 3 ≤ t)).trans_eq
    (by ring)
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) s).trans ?_
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (by norm_num : (3/4:ℝ)^3 ≤ 2⁻¹) (t^3)).trans ?_
  rw [inv_pow,invPower,inv_le_inv₀ (by positivity) (power_pos large _)]
  unfold power
  exact_mod_cast local_power_size big dim (by decide : 2020 ≤ 6130)

theorem local_probe_size (big : 6000001 ≤ t) (dim : n ≤ (2^t)^14350000) :
    (n^6130)^(t^4) ≤ 2^(t^7) := by
  refine (Nat.pow_le_pow_left (local_power_size big dim le_rfl) (t^4)).trans_eq ?_
  rw [← pow_mul,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
