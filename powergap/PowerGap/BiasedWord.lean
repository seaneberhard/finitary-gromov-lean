/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BiasIteration
public import PowerGap.ThirdBias

/-! A word with positive real trace and a small sum of absolute power traces, starting from a single relative letter in the prescribed bias range. -/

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

def BiasedWord (t L : ℕ) (J : E →L[ℝ] E) (W : Rot E) : Prop :=
  invPower t 68610 ≤ tau (op W) ∧ ShortTail L J W

theorem CanSquare.finish (big : 600001 ≤ t) (p : CanSquare D J q L (2*invPower t 70630))
    (mix : CanMix D J q L (2*invPower t 70630))
    (v : V ∈ D^n) (lo : invPower t 1000 ≤ tau (op V)) (hi : bias J V ≤ 1/100) :
    ∃ W ∈ D^(n+(2*n+4*q)+4*q), BiasedWord t L J W := by
  obtain ⟨U,u,r⟩ := p n v
  obtain ⟨W,w,e,x⟩ := mix _ _ v u hi (r.second hi)
  exact ⟨W,w,real_third big lo hi r e (by decide) (by decide),x⟩

theorem CanSquare.word (big : 600001 ≤ t) (p : CanSquare D J q L (2*invPower t 70630))
    (mix : CanMix D J q L (2*invPower t 70630))
    (one : 1 ∈ D) (v : V ∈ D) (start : StartingBias t J V) :
    ∃ W ∈ D^(t^21186001*(q+1)), BiasedWord t L J W := by
  obtain ⟨m,c,Z,z,b,e⟩ := p.stop big (by simpa using v : V ∈ D^1) start
  obtain ⟨W,w,a⟩ := p.finish big mix z b e
  have l := (length_twice (length_twice c)).trans (finish_length big q)
  exact ⟨W,pow_subset_pow_right one (by omega) w,a⟩

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

theorem Design.word (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K)
    (v : V ∈ relatives a R) (start : StartingBias t J V) :
    ∃ W ∈ (relatives a R)^(t^21186001*(q+1)), BiasedWord t (t^(powerLength t (finrank ℝ E))) J W :=
  (d.can_square p).word big (d.can_mix p) (Ready.has_one p) v start

end Sketch
end BGT.Gap.Power.Rotations
