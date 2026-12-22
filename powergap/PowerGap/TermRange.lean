/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermClock
public import PowerGap.LocalCentral
public import PowerGap.RotationDistance

/-! Word-length accounting for the orbit pairs and all three transfers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


def lastHorizon (u : ℕ) := (2:ℕ)^(u^843240)

theorem terminal_lengths (big : 6000001 ≤ t) (lo : t^14350000 ≤ u) :
    bothTurns t ≤ lastHorizon u ∧
    firstTurn t * 2^(u^843036) + firstTurn t * 2^(u^843036) ≤ lastHorizon u := by
  have tp : 0 < t := by omega
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have up : 0 < u := by omega
  refine ⟨(first_turn_le big lo).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right up (by decide))),?_⟩
  rw [firstTurn,← two_mul,← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have e := ((Nat.pow_le_pow_right tp (by decide : 8 ≤ 14350000)).trans lo).trans
    (Nat.le_self_pow (by decide : (843036:ℕ) ≠ 0) u)
  have p : 1 ≤ u^843036 := one_le_pow₀ (by omega)
  have j := Summand.step b (by decide : 843036 < 843240) (by decide : 3 ≤ 6000001)
  omega

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (Rot E)] {T : Finset (Rot E)} {U V W : Rot E}

theorem terminal_range (one : 1 ∈ T) (sym : T⁻¹ = T)
    (big : 6000001 ≤ t) (lo : t^14350000 ≤ u) :
    T ⊆ T^(lastHorizon u) ∧ T^(bothTurns t) ⊆ T^(lastHorizon u) ∧
      (T^(firstTurn t))^(2^(u^843036)) ⊆ T^(lastHorizon u) ∧
      ∀ U ∈ (T^(firstTurn t))^(2^(u^843036)),
      ∀ V ∈ (T^(firstTurn t))^(2^(u^843036)), U⁻¹*V ∈ T^(lastHorizon u) := by
  obtain ⟨a,b'⟩ := terminal_lengths big lo
  rw [← pow_mul]
  refine ⟨?_,pow_subset_pow_right one a,pow_subset_pow_right one ((Nat.le_add_right _ _).trans b'),
    fun _ x _ y => pow_subset_pow_right one b' (sym_word_mul (sym_word_inv sym x) y)⟩
  simpa only [pow_one] using pow_subset_pow_right one (show 1 ≤ lastHorizon u by
    unfold lastHorizon;exact one_le_pow₀ (by decide))

theorem terminal_pair (one : 1 ∈ T) (sym : T⁻¹ = T) (u : U ∈ T) (v : V ∈ T)
    (w : W ∈ T) : U⁻¹*V ∈ T^8 ∧ (turn W U)⁻¹*turn W V ∈ T^8 := by
  have h (X : Rot E) (x : X ∈ T) : X ∈ T^1 := by simpa
  have r (X : Rot E) (x : X ∈ T) : turn W X ∈ T^3 :=
    sym_word_conj sym one (h X x) (h W w) le_rfl
  exact ⟨pow_subset_pow_right one (by decide : 1+1 ≤ 8)
    (sym_word_mul (sym_word_inv sym (h U u)) (h V v)),
    pow_subset_pow_right one (by decide : 3+3 ≤ 8)
      (sym_word_mul (sym_word_inv sym (r U u)) (r V v))⟩

end Sketch
end BGT.Gap.Power.Rotations
