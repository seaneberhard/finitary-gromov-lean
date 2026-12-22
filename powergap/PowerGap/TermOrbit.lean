/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermTogether
public import PowerGap.TermOne
public import PowerGap.TermCount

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

set_option maxHeartbeats 130000 in
theorem Design.terminal_orbit
    (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (pilot : FastPilot t)
    (size : TerminalSize t (finrank ℝ E) e (splitSize t (finrank ℝ E)))
    (step : j+t^806640 ≤ t^816050)
    (seed : W ∈ (relatives S R)^orbitLength t q j)
    (light : Disc.AtLevel t 815400 W)
    (sub : b ⊆ (relatives S R)^orbitLength t q j)
    (apart : Apart b (fixedR t)) (net : Net (b.image (turn W)) (fixedS t) c) :
    b.card ≤ 2^(finrank ℝ E*t^1547999)*c.card := by
  classical
  let := Ready.nontrivial p
  let T := (relatives S R)^orbitLength t q j
  let F' := (T^8)^(lastHorizon t)
  have one : 1 ∈ T := one_mem_pow (Ready.has_one p)
  have sym : T⁻¹ = T := by unfold T;rw [← inv_pow,relatives_inv]
  have high : 4550015 ≤ 2*e := (by decide : 4550015 ≤ 2*2362900).trans (Nat.mul_le_mul_left 2 size.high)
  obtain ⟨P,pl⟩ := d.boundary_plane scale p high step
  have centr (Y) (y : Y ∈ F') : J*op Y = op Y*J := by
    unfold F' T at y
    rw [← pow_mul,← pow_mul] at y
    exact word_central p.left y
  exact terminal_orbit_count (D:=T) size pilot p.scale one sym seed light p.units
    centr pl d.rank sub apart net

end Sketch
end BGT.Gap.Power.Rotations
