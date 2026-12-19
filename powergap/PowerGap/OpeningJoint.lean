/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningSafe
public import PowerGap.OpeningScales

/-! The fine edge test and the powered code share the orbit cost on the first interval. -/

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

theorem Design.opening_fiber {b₀ : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^46400)
    (sub : a ⊆ (relatives s₀ R)^orbitLength t q j) (sep : Apart a (resolution t j))
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J)
    (start : OpeningWord t b₀ J W)
    (orbit : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ intermediate t j) :
    a.card ≤ 2^(finrank ℝ E*t^(254315-2*b₀)) := by
  let := Ready.nontrivial p
  have ed : dR E ≤ power t 300000 := Nat.cast_le.mpr p.dim
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  obtain ⟨_,_,w,_⟩ := digit_relative big scale.hi (dR_nonneg E) ed
  obtain ⟨sm,fit⟩ := opening_room big step (dR_nonneg E) ed
  obtain ⟨T,sz,cut⟩ := start.edges_cut big K
    (d.rank.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨y,inside,ap,card⟩ := fiber_cells p.units sep
    (balancedLength_pos big b₀) (inv_pos.mpr (tower_pos t 46530)) (opening_fit big) fit
    (inv_nonneg.mpr (tower_pos _ _).le) sm w (inv_nonneg.mpr (tower_pos _ _).le)
    (fun A u B v ne near => d.local_pairs scale p
      (step.trans (Nat.pow_le_pow_right (by omega) (by decide))) (sub u) (sub v)
      (sep A u B v ne) near) cut (opening_steps start.hi big j) orbit
  have v := start.cell big arc p.units none
    (fun _ x _ z => Ready.safe_orbit p step (sub (inside x)) (sub (inside z))) ap
    (opening_coarse big (Ready.gap_initial scale p none) j) U (fun _ h => orbit _ (inside h)) (opening_motion start.hi big j)
  refine (card.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (opening_price start.hi big sz)) v)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (opening_price_sum start.hi big _)

theorem Design.opening_orbit {b₀ : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^46400)
    (g : Net ((relatives s₀ R)^orbitLength t q j) (resolution t j) a)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J)
    (start : OpeningWord t b₀ J W)
    (net : Net (a.image (turn W)) (intermediate t j) b) :
    a.card ≤ 2^(finrank ℝ E*t^(254315-2*b₀))*b.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply d.opening_fiber scale p step ((filter_subset _ _).trans g.subset)
    (g.apart.restrict (filter_subset _ _)) none start (U := U)
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
