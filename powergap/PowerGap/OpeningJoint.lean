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
    (p : Ready big i h s₀ R J K) (_d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^82000)
    (sub : a ⊆ (relatives s₀ R)^orbitLength t q j) (sep : Apart a (fixedR t))
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J)
    (start : OpeningWord t b₀ J W) (sharp : 2*b₀+215400 ≤ e+34)
    (orbit : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ fixedS t) :
    a.card ≤ 2^(finrank ℝ E*t^(openPrice e b₀)) := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  have v := start.cell big arc p.units sharp none
    (fun _ x _ z => Ready.safe_orbit p step (sub x) (sub z)) sep
    (fixed_floor big _ (by omega)) U
    (Ready.common_orbit p U (L := orbitLength t q j) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (length_mono t q step))) sub)
    orbit (opening_motion start.hi big (t^32) e)
  have hv := start.hi
  have := openIndex_range e
  exact v.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < t) (by unfold openPrice; omega))))

theorem Design.opening_orbit {b₀ : ℕ} (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (d : Design law Q q t i h s₀ R J K)
    (step : j ≤ t^82000)
    (g : Net ((relatives s₀ R)^orbitLength t q j) (fixedR t) a)
    (none : NoStart t e ((relatives s₀ R)^openingSpan t q) J)
    (start : OpeningWord t b₀ J W) (sharp : 2*b₀+215400 ≤ e+34)
    (net : Net (a.image (turn W)) (fixedS t) b) :
    a.card ≤ 2^(finrank ℝ E*t^(openPrice e b₀))*b.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply d.opening_fiber scale p step ((filter_subset _ _).trans g.subset)
    (g.apart.restrict (filter_subset _ _)) none start sharp (U := U)
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
