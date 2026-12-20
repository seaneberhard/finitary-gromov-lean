/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulsePacking
public import PowerGap.SquareRefinement

/-! Refine an assigned net at a fixed length. The coarse net only needs to cover, with no assumption of maximum cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


set_option exponentiation.threshold 25000000
variable {t i h e j : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {a b : Finset (Rot E)} [Finite I] [DecidableEq (Rot E)]

def squareFee (t w d : ℕ) := t^52*((4*w)^2+4*d)

theorem Design.fine_compare (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (step : j ≤ t^1164650)
    (coarse : Net ((relatives S R)^orbitLength t q j) (fixedR t) a)
    (fine : Net ((relatives S R)^orbitLength t q j) (fixedFine t) b) :
    b.card ≤ 2^(squareFee t (finrank ℝ Q) (finrank ℝ E))*a.card := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 3000001 := Nat.cast_le.mpr p.dim
  obtain ⟨_,sm,rad⟩ := fixed_columns big (dR_nonneg E) ed
  obtain ⟨fit,low⟩ := fixed_record big (dR_nonneg E) ed
  obtain ⟨f,h⟩ := coarse.assign
  refine card_le_mul_card_image_of_maps_to (f := f) (fun U u => (h _ (fine.subset u)).1) _ ?_
  intro X _
  apply square_refine (U := X) p.units (fine.apart.restrict (filter_subset _ _))
    (inv_pos.mpr (tower_pos _ _)) fit low (inv_nonneg.mpr (tower_pos _ _).le) sm rad
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ (fine.subset v)).2
  intro Y y Z z ne near
  have u := (mem_filter.mp y).1
  have v := (mem_filter.mp z).1
  exact d.pulse_pairs scale p step (fine.subset u) (fine.subset v)
    (fine.apart Y u Z v ne) near

end Sketch
end BGT.Gap.Power.Rotations
