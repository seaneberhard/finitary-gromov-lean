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

set_option maxHeartbeats 120000 in
theorem Design.boundary_plane
    (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 4578015 ≤ 2*e)
    (step : j+t^843240 ≤ t^852650) :
    let T := (relatives S R)^orbitLength t q j
    let L := (T^8)^(lastHorizon t)
    ∃ P : Submodule ℝ E, ScalarPlane L (termSmall L t) J P (finrank ℝ Q) (termE t 844180) := by
  intro T L
  have w : L ⊆ ((relatives S R)^orbitLength t q (j+t^843240))^8 :=
    terminal_shift (t:=t) (q:=q) (j:=j) (Ready.has_one p)
  exact d.slice_common (j:=j+t^843240) (D:=L) (F:=termSmall L t) scale p high step
    (by decide : 8 ≤ 32) w (filter_subset _ _) (termSmall_fit (D:=L) (u:=t) big)

end Sketch
end BGT.Gap.Power.Rotations
