/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BiasBudget

/-! Stop at the first small bias and prove that this last value cannot be too small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

set_option exponentiation.threshold 1200000
variable {t i h q n : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)] {D : Finset (Rot E)}

def StartingBias (t : ℕ) (J : E →L[ℝ] E) (V : Rot E) : Prop :=
  invPower t 1000 ≤ tau (op V) ∧ invPower t 20300 ≤ 1-bias J V

theorem CanSquare.advance (big : 600001 ≤ t) (p : CanSquare D J q L (2*invPower t 20350))
    (v : V ∈ D^n) (start : StartingBias t J V) (k : ℕ) :
    ∃ m, m+4*q ≤ 2^k*(n+4*q) ∧ ∃ W ∈ D^m, invPower t 1000 ≤ tau (op W) ∧
      (bias J W ≤ 1/100 ∨ (1+1/200)^k*invPower t 20300 ≤ 1-bias J W) := by
  induction k with
  | zero => exact ⟨n,by simp,V,v,start.1,Or.inr (by simpa using start.2)⟩
  | succ k ih =>
    obtain ⟨m,c,W,w,b,e⟩ := ih
    by_cases lo : bias J W ≤ 1/100
    · exact ⟨m,c.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ _))),W,w,b,Or.inl lo⟩
    have d := e.resolve_left lo
    have g : invPower t 20300 ≤ 1-bias J W :=
      (le_mul_of_one_le_left (invPower_pos big _).le
        (one_le_pow₀ (by norm_num))).trans d
    obtain ⟨Z,z,a⟩ := p m w
    refine ⟨_,length_twice c,Z,z,last_bias big (le_of_not_ge lo) a.real,Or.inr ?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left d (by norm_num)).trans
      (deficit_grows big g (le_of_not_ge lo) a.upper)

theorem CanSquare.stop (big : 600001 ≤ t) (p : CanSquare D J q L (2*invPower t 20350))
    (v : V ∈ D^n) (start : StartingBias t J V) :
    ∃ m, m+4*q ≤ 2^biasSteps t*(n+4*q) ∧ ∃ W ∈ D^m, invPower t 1000 ≤ tau (op W) ∧
      bias J W ≤ 1/100 := by
  obtain ⟨m,c,W,w,b,e⟩ := p.advance big v start (biasSteps t)
  refine ⟨m,c,W,w,b,e.resolve_right ?_⟩
  have a := (invPower_pos big _).trans_le (b.trans (real_le_bias J _))
  linarith only [enough_steps big,a]

end Sketch
end BGT.Gap.Power.Rotations
