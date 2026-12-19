/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapCosts

/-! Count first the exceptional directions, then the separated representatives by the trace polynomial. -/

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

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem Design.gap_fiber (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (_d : Design law Q q t i h s₀ R J K)
    (_step : j ≤ t^119040) (inside : j ≤ n)
    (fit : l+2 ≤ 29810) (lo : 20 ≤ l) (sharp : 211500+3*l ≤ e+3300)
    (b : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (sub : a ⊆ (relatives s₀ R)^orbitLength t q j) (sep : Apart a (fixedR t))
    (_tail : Disc.Light (t^(powerLength t (finrank ℝ E))) W) (main : SparseAd t e W H)
    (orbit : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ fixedS t) :
    a.card ≤ 2^(finrank ℝ E*t^(gapCharge l)) := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have v := main.gap_cell big arc p.units scale.hi b fit lo sharp
    (fun _ x _ z => Ready.gap_orbit p inside (sub x) (sub z)) sep
    (fixed_floor big _ (by omega)) U
    (Ready.common_orbit p U (L := orbitLength t q j) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (length_mono t q inside))) sub)
    orbit (gap_motion big (t^32) (finrank ℝ E) fit)
  exact v.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < t) (by unfold gapCharge; omega))))

theorem Design.gap_orbit (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (_step : j ≤ t^119040) (inside : j ≤ n)
    (fit : l+2 ≤ 29810) (lo : 20 ≤ l) (sharp : 211500+3*l ≤ e+3300)
    (g : Net ((relatives s₀ R)^orbitLength t q j) (fixedR t) a)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (_tail : Disc.Light (t^(powerLength t (finrank ℝ E))) W) (main : SparseAd t e W H)
    (net : Net (a.image (turn W)) (fixedS t) b) :
    a.card ≤ 2^(finrank ℝ E*t^(gapCharge l))*b.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply d.gap_fiber scale p _step inside fit lo sharp none ((filter_subset _ _).trans g.subset)
    (g.apart.restrict (filter_subset _ _)) _tail main (U := U)
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
