/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedWindow
public import PowerGap.AverageMotion
public import PowerGap.RotationNets

/-! The terminal ascent uses one unfiltered covering of an almost fixed subspace. -/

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

open TensorProduct
variable {W : Rot E} {H : Submodule ℝ (E ⊗[ℝ] E)}

theorem fixed_fit (big : 6000001 ≤ t) :
    1+fixedR t/8 ≤ 2^(t^40)*(fixedR t/8) := by
  have m : 9*tower t 39 ≤ tower t 40 := by
    have b := (by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big 39 (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have w : (9:ℝ) ≤ tower t 40 * fixedR t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fixed_floor big _ (show t^32 ≤ t^32+1 by omega)) (tower_pos _ _).le)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact m
  have d : fixedR t ≤ 1 := dyadic_small _ _
  unfold tower at w
  linarith only [d,w]

theorem fixed_rank_bound {d : ℕ} (big : 6000001 ≤ t) (scale : BlockScale t d e) (top : e < 2362900) :
    t^40*(8*t^(2*e+2-powerLength t d)) ≤ d*t^1547999 := by
  have g := projected_band big top scale.lower
  rw [Nat.mul_left_comm,← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans (le_trans (Nat.pow_le_pow_right (by omega) (by omega :
      40+(2*e+2-powerLength t (d))+1 ≤ e+1547999))
      ((pow_add t e 1547999).le.trans (Nat.mul_le_mul_right _ scale.lower))))

omit [DecidableEq (Rot E)] in
theorem orbit_bound {r δ : ℝ} {l L : ℕ} [Nontrivial E]
    (cut : ‖adAverage W L*Hᗮ.starProjection‖ ≤ 1/2) (lp : 0 < L)
    (p : 0 < r) (fit : 1+r/8 ≤ 2^l*(r/8)) (room : 8*((L:ℝ)*δ) ≤ r)
    (h : Apart a r) (U : Rot E) (v : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ δ) :
    a.card ≤ 2^(l*finrank ℝ H) := by
  refine almost_fixed_count (f := fun V => point (U⁻¹ * V))
    (P := H) (adAverage_bound W L) cut p fit room
    (fun V _ => (point_unit (U⁻¹*V)).le) ?_ ?_
  · intro V hv
    exact ad_motion lp ((turn_relative U V W).le.trans (v V hv))
  · intro V hv Z hz ne
    change r < separation (U⁻¹*V) (U⁻¹*Z)
    rw [separation_left]
    exact h V hv Z hz ne

omit [DecidableEq (Rot E)] in
theorem SparseAd.fixed_cell [Nontrivial E] (big : 6000001 ≤ t) (w : SparseAd t e W H)
    (scale : BlockScale t (finrank ℝ E) e) (top : e < 2362900)
    (h : Apart a (fixedR t)) (U : Rot E) (v : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ fixedS t) :
    a.card ≤ 2^(finrank ℝ E*t^1547999) := by
  exact (orbit_bound w.2.2 (pow_pos (by omega : 0 < t) _) (show 0 < fixedR t from dyadic_pos _ _) (fixed_fit big)
    (inter_room big (t^32) (finrank ℝ E)) h U v).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ w.2.1).trans (fixed_rank_bound big scale top)))

theorem SparseAd.fixed_orbit [Nontrivial E] (big : 6000001 ≤ t)
    (scale : BlockScale t (finrank ℝ E) e) (top : e < 2362900) (apart : Apart a (fixedR t)) (main : SparseAd t e W H)
    (net : Net (a.image (turn W)) (fixedS t) b) :
    a.card ≤ 2^(finrank ℝ E*t^1547999)*b.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply main.fixed_cell big scale top (apart.restrict (filter_subset _ _)) U
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations
