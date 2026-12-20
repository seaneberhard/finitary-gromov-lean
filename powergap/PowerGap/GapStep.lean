/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapWord

/-! Start from the dimension obstruction alone, then carry only a word from one interval to the next. -/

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

set_option exponentiation.threshold 4800000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 2400001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem Design.gap_step (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (lo : 400 < b₀) (hi : b₀ ≤ 266548) (band : ((Rotations.splitAt e)+10)+b₀ ≤ e) (high : b₀ ≤ openStart e)
    (fit : (gapIndex b₀-3)+8 < 135310) (long : 532852 ≤ w)
    (fee : 2001505+133273 ≤ 801479+800610+w) (room : z+t^w ≤ t^533140)
    (m : W ∈ (relatives s₀ R)^orbitLength t q z)
    (seed : BiasedWord t (t^(powerLength t (finrank ℝ E))) J W) (pos : invPower t b₀ ≤ tau (op W)) :
    ∃ V ∈ (relatives s₀ R)^orbitLength t q (z+2*t^w),
      invPower t (b₀-1) ≤ tau (op V) ∧ Disc.Light (t^(powerLength t (finrank ℝ E))) V := by
  apply d.gap_word scale p lo hi band long
  intro gap
  have a := gap_index_fits lo hi
  have sharp : 801500+3*gapIndex b₀ ≤ max 804980 (e+1350) := by
    have := scale.lo
    unfold openStart openIndex openDim at high
    unfold gapIndex
    omega
  obtain ⟨j,_,step,f,c,o,price,tr⟩ := d.arc_gap_window scale p fee a.2.1 a.1 sharp gap room m seed
  exact d.arc_gap_ascent scale p o step.le lo hi sharp fit gap price (fun V v => pos.trans (tr V v))

end Sketch
end BGT.Gap.Power.Rotations
