/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermTogether
public import PowerGap.SliceCommon
public import PowerGap.TermShift

/-! A uniform terminal orbit estimate from a single light word. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

variable {r h : ℕ}
set_option maxHeartbeats 160000 in
theorem terminal_orbit_count [Nontrivial E]
    (size : TerminalSize t (finrank ℝ E) e h)
    (pilot : FastPilot t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (seed : W ∈ D)
    (light : Disc.AtLevel t 912000 W)
    (s : ScalarList J K)
    (centr : ∀ Y ∈ (D^8)^(lastHorizon t), J*op Y = op Y*J)
    (pl : ScalarPlane ((D^8)^(lastHorizon t)) (termSmall ((D^8)^(lastHorizon t)) t)
      J P r (termE t 904180))
    (small : r ≤ t^h)
    (sub : b ⊆ D)
    (apart : Apart b (fixedR t)) (net : Net (b.image (turn W)) (fixedS t) c) :
    b.card ≤ 2^(finrank ℝ E*t^1617999)*c.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply terminal_cell (u:=t) (C:=b.filter (fun V => f (turn W V) = turn W U)) (T:=D) (W:=W) (U:=U) (J:=J) (r:=r) (P:=P) size pilot base one sym seed light s centr pl small
    ((filter_subset _ _).trans sub) (apart.restrict (filter_subset _ _))
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
