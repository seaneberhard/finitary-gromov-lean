/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationNets

/-! Count the fibers of conjugation at two different resolutions using one cut of the averaging operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l e : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

theorem SparseAd.cell [Nontrivial E] (big : 600001 ≤ t) (w : SparseAd t e W H)
    (p : 0 < r) (fit : 1+r/8 ≤ 2^l*(r/8)) (room : 8*(power t (powerLength t (finrank ℝ E))*δ) ≤ r)
    (h : Apart a r) (U : Rot E) (v : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ δ) :
    a.card ≤ 2^(l*(8*t^(2*e+2-74000))) := by
  refine (almost_fixed_count (f := fun V => point (U⁻¹ * V))
    (P := H) (adAverage_bound W _) w.2.2 p fit room
    (fun V _ => (point_unit (U⁻¹*V)).le) ?_ ?_).trans ?_
  · intro V hv
    exact ad_motion (pow_pos (by omega : 0 < t) _) ((turn_relative U V W).le.trans (v V hv))
  · intro V hv Z hz ne
    change r < separation (U⁻¹*V) (U⁻¹*Z)
    rw [separation_left]
    exact h V hv Z hz ne
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (w.2.1.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < t)
      (by have := powerLength_lo t (finrank ℝ E); omega)))))

variable [DecidableEq (Rot E)]

theorem SparseAd.orbit [Nontrivial E] (big : 600001 ≤ t) (w : SparseAd t e W H)
    (p : 0 < r) (fit : 1+r/8 ≤ 2^l*(r/8)) (room : 8*(power t (powerLength t (finrank ℝ E))*δ) ≤ r)
    (h : Apart a r) (net : Net (a.image (turn W)) δ b) :
    a.card ≤ 2^(l*(8*t^(2*e+2-74000)))*b.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply w.cell big p fit room (h.restrict (filter_subset _ _)) U
  intro V hv
  obtain ⟨v,e⟩ := mem_filter.mp hv
  have g := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [e,separation_symm] at g
  exact g

end Sketch
end BGT.Gap.Power.Rotations
