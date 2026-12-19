/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AlignedLetters

/-! Use a length-two word in the moderate bias case. In the small bias case one squaring suffices because the first two traces are already controlled. -/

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

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {t i h : ℕ} {big : 600001 ≤ t}

variable {I : Type} [Finite I] {a : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable {s₀ : Finset I}

variable [DecidableEq (Rot E)] {q : ℕ}

theorem starting_letter (p : Ready big i h a R J K) :
    TraceStart t J (relatives a R) := trace_choice p

set_option exponentiation.threshold 22000000 in
theorem Design.biased (p : Ready big i h a R J K) (d : Design law Q q t i h a R J K) :
    ∃ W ∈ (relatives a R)^(t^21186001*(q+1)), BiasedWord t (t^(powerLength t (finrank ℝ E))) J W := by
  have sqr := d.can_square p
  have one := Ready.has_one p
  rcases starting_letter p with ⟨V,v,b,g⟩|⟨V,v,b,g⟩
  · obtain ⟨Z,z,e⟩ := sqr 2 v
    have hi : invPower t 70620 ≤ 1-bias J Z :=
      (g.trans (le_mul_of_one_le_left ((invPower_pos big _).le.trans g)
        (by norm_num : (1:ℝ) ≤ 1+1/200))).trans (deficit_grows big g b.le e.upper)
    obtain ⟨m,c,T,u,lo,small⟩ := CanSquare.stop big sqr z ⟨last_bias big b.le e.real,hi⟩
    obtain ⟨W,w,y⟩ := CanSquare.finish big sqr (d.can_mix p) u lo small
    have l := length_twice (length_twice c)
    have lim : 2^(biasSteps t + 2)*(2*2+4*q+4*q) ≤ t^21186001*(q+1) := by
      rw [pow_add,mul_assoc,show 21186001=21186000+1 by decide,pow_succ t 21186000,mul_assoc]
      apply Nat.mul_le_mul (steps_length big)
      exact le_trans (by omega : 2^2*(2*2+4*q+4*q) ≤ 40*(q+1)) (Nat.mul_le_mul_right _ (by omega))
    have a := l.trans lim
    exact ⟨W,pow_subset_pow_right one (by omega) w,y⟩
  obtain ⟨W,w,e⟩ := sqr 1 (by simpa using v : V ∈ (relatives a R)^1)
  have l : 2*1+4*q ≤ t^21186001*(q+1) :=
    le_trans (by omega : 2*1+4*q ≤ 4*(q+1)) (Nat.mul_le_mul_right _
      (le_trans (by omega : 4 ≤ t) (Nat.le_self_pow (by decide) _)))
  have u : invPower t 34223 ≤ bias J V := b.trans (Complex.abs_re_le_norm (ctau J (op V)))
  exact ⟨W,pow_subset_pow_right one l w,
    (keep_bias big u (by decide : 34223+34223 < 68610) (by decide)).trans e.real,e.tail g⟩

end Sketch
end BGT.Gap.Power.Rotations
