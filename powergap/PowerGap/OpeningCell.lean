/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningCuts
public import PowerGap.ThinImages
public import PowerGap.RotationNets
public import PowerGap.CommonGuard

/-! Conjugators near one value of the orbit have low entropy at the coarser resolution. -/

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

variable {D a : Finset (Rot E)} [Nontrivial E]

theorem OpeningWord.cell [DecidableEq (Rot E)] {b₀ : ℕ} (w : OpeningWord t b₀ J W) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (sl : ScalarList J K)
    (sharp : 2*b₀+211500 ≤ e+34) (b : NoStart t e D J)
    (safe : ∀ X ∈ a, ∀ Y ∈ a, SafePair t D J (X⁻¹*Y))
    (ap : Apart a r) (hr : startRadius t ≤ r)
    (U : Rot E)
    (guard : Common t D J (univ : Finset a) (fun X : a => U⁻¹*(X:Rot E)))
    (orb : ∀ X ∈ a, separation (turn W U) (turn W X) ≤ δ)
    (room : power t (2*b₀) * δ ≤ invPower t (openIndex e+2)) :
    a.card ≤ 2^(finrank ℝ E*t^((openPrice e b₀-10)+5)) := by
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
  have r₀ := w.hi
  have ix := openIndex_range e
  apply Common.thin guard (j := openPrice e b₀-10) big scale sl b hr (by unfold openPrice; omega)
  intro A sub thin
  have u : finrank ℝ E ≤ t^(openDim e) := by
    unfold openDim
    rcases le_total 300000 (max 213650 (e+1)) with h|h
    · rw [min_eq_left h]; exact scale.max
    rw [min_eq_right h]
    exact scale.upto.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  obtain ⟨P,rank,cut⟩ := w.cut (e := e) big u
  have q : SafeFamily t D J A f :=
    fun X hx Y hy => p X (sub hx) Y (sub hy)
  apply SafeFamily.fixed_count w.lo w.hi q big scale sl b thin cut rank
  intro X _
  exact (ad_motion (balancedLength_pos big b₀)
    ((turn_relative U X W).le.trans (orb X X.property))).trans room

end Sketch
end BGT.Gap.Power.Rotations
