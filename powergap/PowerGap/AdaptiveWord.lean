/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningSpan
public import PowerGap.AdaptiveStop
public import PowerGap.OrbitRestart

/-! Resolving the preliminary alternatives gives a single positive-trace word with a long tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 451000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem Design.adaptive_word (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (start : ¬NoStart t e ((relatives s₀ R)^openingSpan t q) J) :
    ∃ W ∈ (relatives s₀ R)^orbitLength t q (t^815810),
      invPower t (openStart e) ≤ tau (op W) ∧ Disc.AtLevel t (powerLength t (finrank ℝ E)) W := by
  have bound := openStart_range e
  have idx := openIndex_range e
  have el := scale.lo
  have cut : openStart e ≤ 735000 := by omega
  have ok : t^(((splitSize t (finrank ℝ E))+10)+openStart e) ≤ finrank ℝ E :=
    (Nat.pow_le_pow_right (by omega : 0 < t) (by rw [scale.split_eq]; omega)).trans scale.lower
  have sqr := d.can_square p cut ok
  have one := Ready.has_one p
  have le := span_base big q
  by_cases hi : ∀ V ∈ (relatives s₀ R)^openingSpan t q, 1/100 < bias J V →
      1-bias J V ≤ arcThreshold t e ^ 2
  · have bad : ¬∀ V ∈ (relatives s₀ R)^openingSpan t q,
        TwoTraces J V → bias J V ≤ invPower t (openIndex e+2) := fun z => start ⟨hi,z⟩
    push Not at bad
    obtain ⟨V,v,u,hv⟩ := bad
    obtain ⟨W,w,con,extra⟩ := sqr _ v
    have l : 2*openingSpan t q+4*q ≤ t^450000001*openingSpan t q :=
      le_trans (by omega : 2*openingSpan t q+4*q ≤ 6*openingSpan t q)
        (Nat.mul_le_mul_right _ (le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide) _)))
    exact ⟨W,pow_subset_pow_right one (l.trans (span_room big q)) w,
      (keep_bias big (show invPower t (openIndex e+2) ≤ bias J V from hv.le)
        (by unfold openStart; omega) le_rfl).trans con.real,extra u⟩
  push Not at hi
  obtain ⟨V,v,b,g⟩ := hi
  obtain ⟨m,c,T,u,lo,small⟩ := d.adaptive_stop scale p v b g.le
  obtain ⟨U,w,r,_⟩ := sqr _ u
  obtain ⟨W,a,f,tail⟩ := d.can_mix p cut ok _ _ u w small (r.second small)
  have l := length_twice (length_twice c)
  have lim : 2^(arcSteps t+2)*(2*openingSpan t q+4*q+4*q) ≤
      t^450000001*openingSpan t q := by
    rw [pow_add,mul_assoc,show 450000001=450000000+1 by decide,pow_succ t 450000000,
      mul_assoc (t^450000000)]
    apply Nat.mul_le_mul (arc_steps_length big)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 128 ≤ t by omega))
    omega
  have k := (l.trans lim).trans (span_room big q)
  exact ⟨W,pow_subset_pow_right one (by omega) a,
    real_third big lo small r f (by unfold openStart; omega) le_rfl,tail⟩

end Sketch
end BGT.Gap.Power.Rotations
