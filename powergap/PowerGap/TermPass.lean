/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermCross
public import PowerGap.TermTolls
public import PowerGap.TermClock

/-! The first pass cleans the complement at the required precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

variable [DecidableEq (Rot E)] {t u w : ℕ}
set_option exponentiation.threshold 120000000

theorem terminal_pass [Nontrivial E]
    (p : TerminalScalar D J P (termE u 788180) (invPower u 72000000))
    (a : ∀ X ∈ relatives s g', MatchWord T P L X (termE u 787720) (termE u 40))
    (sub : T^(bothTurns t) ⊆ D)
    (big : 6000001 ≤ t) (lo : t^14800000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001) (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower (u^17000000) 5 < ud (g' i) (g' j)) :
    ∃ A, UDSeparated A (invPower (u^17000000) 5) ∧
      s.card ≤ A.card^(t^4)*2^(t^16*finrank ℝ E) ∧
      ∀ X ∈ A, MatchWord (T^(firstTurn t)) P L X
        ((firstTurn t:ℝ)*termE u 787720) (termE u 787180) := by
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  obtain ⟨l,r,fine⟩ := first_clock big lo hi
  obtain ⟨room,price,_⟩ := first_errors big lo
  obtain ⟨e,lim,_,_,_,_,small⟩ := termE_small b
  exact terminal_cross p a sub (termE_pos _ _).le (termE_pos _ _).le lim e big l r
    (dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) fine room price small ne sep

end Sketch
end BGT.Gap.Power.Rotations
