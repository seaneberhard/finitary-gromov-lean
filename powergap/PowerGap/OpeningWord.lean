/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyBounds
public import PowerGap.RotationDistance
public import PowerGap.TraceBlock

/-! A large trace either starts an interval of power cancellation or forces a resonance visible to one of the low-degree filters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

set_option exponentiation.threshold 25000000
variable {t e d f i L : ℕ} {big : 6000001 ≤ t}
def RawOpening (t : ℕ) (J : E →L[ℝ] E) (W : Rot E) : Prop :=
  openingTrace t ≤ |tau (op W)| ∧
  ∀ i, 0 < i → i ≤ openingLength t → bias J (W^i) ≤ openingLimit t

omit [FiniteDimensional ℝ E] in
theorem SafePair.first (p : SafePair t D J V)
    (q : ℕ) (hq : q ≤ openingPowers t) : V^q ∈ D :=
  p.powers q (hq.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (arcLength_pos t))))

theorem SafePair.start_or_high (p : SafePair t D J V) (big : 6000001 ≤ t)
    (b : NoStart t e D J) (tr : openingTrace t ≤ |tau (op V)|) :
    RawOpening t J V ∨ ∃ q ∈ Icc 1 (openingPowers t), 1/100 < bias J (V^q) := by
  by_cases high : ∃ q ∈ Icc 1 (openingPowers t), 1/100 < bias J (V^q)
  · exact Or.inr high
  have low (q : ℕ) (a : 0 < q) (z : q ≤ openingPowers t) :
      bias J (V^q) ≤ 1/100 :=
    le_of_not_gt (fun bad => high ⟨q,mem_Icc.mpr ⟨a,z⟩,bad⟩)
  refine Or.inl ⟨tr,?_⟩
  intro i ip hi
  have u := two_openingLength big
  have v : i ≤ openingPowers t := by omega
  apply le_trans _ (invPower_mono big (show 1002 ≤ openIndex e+2 by have := openIndex_range e; omega))
  apply b.low (p.first i v) (low i ip v)
  rw [← pow_mul]
  exact low _ (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
