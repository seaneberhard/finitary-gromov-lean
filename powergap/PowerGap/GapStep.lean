/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NestedDirect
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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_sharp (high : b₀ ≤ openStart e) :
    2*gapIndex b₀ ≤ min 510016 (max 2016 (min e 3000001-2234500+16)) := by
  unfold openStart openIndex at high
  unfold gapIndex
  generalize min e 3000001-2234500 = m at high ⊢
  omega

theorem Design.observed_gap_step (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (lo : 50 < b₀) (hi : b₀ ≤ 623116) (band : ((Rotations.splitAt e)+10)+b₀ ≤ e) (high : b₀ ≤ openStart e)
    (fit : (gapIndex b₀-3)+8 < 311577) (long : 766392 ≤ w)
    (fee : 1512209+3 ≤ gapCharge (gapIndex b₀)+w) (room : z+t^w ≤ t^766580)
    (m : W ∈ (relatives s₀ R)^orbitLength t q z)
    (seed : BiasedWord t (powerLength t (finrank ℝ E)) J W) (pos : invPower t b₀ ≤ tau (op W)) :
    ∃ V ∈ (relatives s₀ R)^orbitLength t q (z+2*t^w),
      invPower t (b₀-1) ≤ tau (op V) ∧ Disc.AtLevel t (powerLength t (finrank ℝ E)) V := by
  apply d.gap_word scale p lo hi band long
  intro gap
  have a := gap_index_fits lo hi
  have sharp := gap_sharp high
  obtain ⟨j,_,step,s,res,f,c,o,price,tr⟩ := d.observed_gap_window (pilot_scale p.scale) scale p fee a.2.1 a.1 sharp gap room m seed
  exact d.observed_gap_ascent scale p o step.le res lo hi sharp fit gap price (fun V v => pos.trans (tr V v))

end Sketch
end BGT.Gap.Power.Rotations
