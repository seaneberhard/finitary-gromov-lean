/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapImages

/-! The coarse part of a conjugacy cell is charged at a price that decreases with the current trace exponent. -/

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
  {r s δ ε : ℝ} {L l k t e j m n i : ℕ}

set_option exponentiation.threshold 1200000

variable {D a : Finset (Rot E)} [Nontrivial E]

theorem gap_cell_at [DecidableEq (Rot E)] (pos : 0 < L)
    (cut : ‖adAverage W L*Hᗮ.starProjection‖ ≤ 1/2)
    (dim : finrank ℝ H ≤ finrank ℝ E*t^(210800-i)) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (sl : ScalarList J K)
    (b : GapAt t e i D J) (fit : i+2 ≤ 29810) (lo : 20 ≤ i)
    (rank : 211500+3*i ≤ e+3300)
    (safe : ∀ X ∈ a, ∀ Y ∈ a, SafePair t D J (X⁻¹*Y))
    (ap : Apart a r) (hr : (tower t 39)⁻¹ ≤ r)
    (U : Rot E)
    (guard : Common t D J (univ : Finset a) (fun X : a => U⁻¹*(X:Rot E)))
    (orb : ∀ X ∈ a, separation (turn W U) (turn W X) ≤ δ)
    (room : (L:ℝ) * δ ≤ invPower t (i+2)) :
    a.card ≤ 2^(finrank ℝ E*t^((210900-(i+i+i))+5)) := by
  classical
  let f := fun X : a => U⁻¹*(X:Rot E)
  have p : SafeFamily t D J (univ : Finset a) f := by
    intro X _ Y _
    unfold f
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
    exact safe _ X.property _ Y.property
  have high : a.card ≤ price univ f r := by
    rw [← Fintype.card_coe,← Finset.card_univ]
    apply card_le_cost
    intro X _ Y _ ne
    have low := ap _ X.property _ Y.property (fun eq => ne (Subtype.ext eq))
    apply lt_of_lt_of_le _ (separation_le (f X) (f Y))
    unfold f
    rwa [separation_left]
  apply high.trans
  have low := scale.lo
  apply Common.thin guard (j := 210900-(i+i+i)) big scale sl b hr (by omega)
  intro A sub thin
  have q : SafeFamily t D J A f :=
    fun X hx Y hy => p X (sub hx) Y (sub hy)
  apply SafeFamily.projected q big scale sl b thin fit (by omega) (by omega) (by omega) (by omega) cut dim
  intro X _
  exact (ad_motion pos
    ((turn_relative U X W).le.trans (orb X X.property))).trans room

theorem SparseAd.gap_cell [DecidableEq (Rot E)] (w : SparseAd t e W H) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (sl : ScalarList J K) (top : e ≤ 300000)
    (b : GapAt t e i D J) (fit : i+2 ≤ 29810) (lo : 20 ≤ i)
    (rank : 211500+3*i ≤ e+3300)
    (safe : ∀ X ∈ a, ∀ Y ∈ a, SafePair t D J (X⁻¹*Y))
    (ap : Apart a r) (hr : (tower t 39)⁻¹ ≤ r)
    (U : Rot E)
    (guard : Common t D J (univ : Finset a) (fun X : a => U⁻¹*(X:Rot E)))
    (orb : ∀ X ∈ a, separation (turn W U) (turn W X) ≤ δ)
    (room : power t (powerLength t (finrank ℝ E)) * δ ≤ invPower t (i+2)) :
    a.card ≤ 2^(finrank ℝ E*t^((210900-(i+i+i))+5)) := by
  exact gap_cell_at (pow_pos (by omega : 0 < t) _) w.2.2
    (orbit_projected_rank big scale top fit rank w) big scale sl b fit lo rank safe ap hr U guard orb room

end Sketch
end BGT.Gap.Power.Rotations
