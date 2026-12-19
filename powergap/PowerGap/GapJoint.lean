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
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^91920) (inside : j ≤ n)
    (fit : l+2 ≤ 23000) (lo : 20 ≤ l)
    (b : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (sub : a ⊆ (relatives s₀ R)^orbitLength t q j) (sep : Apart a (resolution t j))
    (tail : ShortTail (t^(powerLength t (finrank ℝ E))) J W) (main : SparseAd t e W H)
    (orbit : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ intermediate t j) :
    a.card ≤ 2^(finrank ℝ E*t^(gapCharge l)) := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 300000 := Nat.cast_le.mpr p.dim
  obtain ⟨_,_,w,_⟩ := digit_relative big scale.hi (dR_nonneg E) ed
  obtain ⟨sm,fit'⟩ := joint_room big step (dR_nonneg E) ed
  obtain ⟨T,sz,cut⟩ := tail.joint_cut big K d.rank
  obtain ⟨y,inside',ap,card⟩ := fiber_cells p.units sep
    (pow_pos (by omega : 0 < t) (powerLength t (finrank ℝ E))) (inv_pos.mpr (tower_pos t 91992)) (fine_fit big) fit'
    (inv_nonneg.mpr (tower_pos _ _).le) sm w (inv_nonneg.mpr (tower_pos _ _).le)
    (fun A u B v ne near => d.local_pairs scale p step (sub u) (sub v)
      (sep A u B v ne) near) cut (two_steps big j (finrank ℝ E)) orbit
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have v := main.gap_cell big arc p.units scale.hi b fit lo (Ready.gap_rank scale p fit b)
    (fun _ x _ z => Ready.gap_orbit p inside (sub (inside' x)) (sub (inside' z))) ap
    (le_max_right _ _) U (fun _ h => orbit _ (inside' h)) (gap_motion big j (finrank ℝ E) fit)
  refine (card.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (joint_price big sz)) v)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (gap_price_sum big _ fit scale.lower (Ready.gap_rank scale p fit b))

theorem Design.gap_orbit (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^91920) (inside : j ≤ n)
    (fit : l+2 ≤ 23000) (lo : 20 ≤ l)
    (g : Net ((relatives s₀ R)^orbitLength t q j) (resolution t j) a)
    (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (tail : ShortTail (t^(powerLength t (finrank ℝ E))) J W) (main : SparseAd t e W H)
    (net : Net (a.image (turn W)) (intermediate t j) b) :
    a.card ≤ 2^(finrank ℝ E*t^(gapCharge l))*b.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply d.gap_fiber scale p step inside fit lo none ((filter_subset _ _).trans g.subset)
    (g.apart.restrict (filter_subset _ _)) tail main (U := U)
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
