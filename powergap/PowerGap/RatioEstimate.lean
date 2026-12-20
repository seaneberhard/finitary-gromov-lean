/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioWindow
public import PowerGap.RatioScoreCost
public import PowerGap.RatioTime

/-! The analytic part for a relative ball. No absolute cardinality bound on the marking or the permutation window is assumed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

open BGT.Walks
variable {G : Type} [Group G] [DecidableEq G]
  {S : Finset G} {P : Law G} {N : ℕ}

namespace Parameters
variable (h : Parameters R m k e L j H)

include h

theorem base_room (p : r ≤ L) : r*(2*L^999999997) ≤ R/2 :=
  (Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16))).trans (h.room p)

theorem estimate (o : Overlap S r P) (p : r ≤ 2*(m*k)) (b : mass S R ≤ H)
    (esc : ∃ x ∈ S^(R/2+1), x ∉ S^(R/2)) :
    ∃ W : Window P ↥(Space P (L^999999997)) (L^999999997),
      Nonempty (Frame W (L^200) (2*j+4) L (((L:ℝ)^999999980)⁻¹)) := by
  have lp := h.lp
  have pl : r ≤ L := by have := h.init_size; omega
  have t := h.room pl
  have a : r*(16*L^999999997) ≤ R := t.trans (by omega)
  have l : r*L^999999997 ≤ R := by
    refine le_trans ?_ a
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
  have np : 0 < L^999999997 := by positivity
  obtain ⟨W⟩ := window_exists (P := P) o.alpha.unit o.alpha.inv np
  have wave := o.gain W (h.thick p) h.one h.wave_large (out o (h.base_room pl) esc)
    (by positivity : 0 < L^999999995) h.wave_start h.wave_time (h.cap_wave o b l) h.wave_cost
  obtain ⟨F⟩ := wave
  have dim : Fintype.card ↥(P.dom^(16*L^999999997)) ≤ (Space P (L^999999997)).card :=
    by rw [Fintype.card_coe]; exact le_rfl
  have pr := h.posL
  refine ⟨W,Frame.from_tests F o pr.le h.drift (Nat.cast_le.mpr h.scale)
    (by have := h.scale; have := h.big; omega) (h.thick p) h.trace_room
    (h.dsmall.trans h.scale) h.score_time h.score_size (by positivity) h.fit h.jp
    dim (cap_test o b a) h.test_high h.test_low⟩

end Parameters

end BGT.Gap.Power.Ratio
