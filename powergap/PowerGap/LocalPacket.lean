/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalLedger

/-! The last displacement is exponentially small even after multiplication by a full list of probes. -/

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

theorem local_packet (len : p ≤ 2^(t^7)) (fine : k+t^7 ≤ 2^(t^2)) :
    (p:ℝ)*((2:ℝ)^(2^(t^2)+1))⁻¹+(p:ℝ)*((2:ℝ)^(2^(t^2)+1))⁻¹ ≤ ((2:ℝ)^k)⁻¹ := by
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (calc
    2*p*2^k ≤ 2*2^(t^7)*2^k := by gcongr
    _ = 2^(k+t^7+1) := by rw [pow_succ,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right fine 1))

theorem local_bracket_length (big : 6000001 ≤ t) (x : p ≤ 2^(t^7)) (y : 1 ≤ p) :
    4*(16^(t^2)*p) ≤ 2^(t^8) := by
  have a := local_span big
  have b := (local_reach big (show 16^(t^2) ≤ 2^(t^7) by omega) x).2
  have c := Nat.mul_le_mul_left (16^(t^2)) (Nat.le_mul_of_pos_right p y)
  omega

end Sketch
end BGT.Gap.Power.Rotations
