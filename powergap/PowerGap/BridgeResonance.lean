/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningFamily

/-! A pairwise resonant family uses a screen with constant auxiliary vector. Its cost has no angular loss. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

open TensorProduct BGT.Gap.Power.Rotations.Sketch.Spectrum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {J K : E →L[ℝ] E}
  {t e : ℕ} {D f : Finset (Rot E)}

theorem resonant_limit (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (b : NoStart t e D J)
    (safe : SafeFamily t D J f id) (thin : ThinFamily f id J)
    (pairs : ∀ U ∈ f, ∀ V ∈ f, U ≠ V → Resonance J (openingPowers t) (U⁻¹*V)) :
    f.card ≤ 2^(finrank ℝ E*t^792488) := by
  have dp : 0 < finrank ℝ E := finrank_pos
  obtain ⟨w⟩ := build_screen (labels_card E) big dp scale.max (lt_of_lt_of_le
    (by decide : 0 < 2) (openingPowers_two big))
    (show openingPowers t ≤ t^792461 from Nat.pow_le_pow_right (by omega) (by decide))
    (by decide : 3 ≤ 100) (by decide)
    (screen_arithmetic_OpeningFamily scale.lo) (by decide : 3 < 796360)
    (by decide : 796360 < 796361)
  have deg := degree_price big (show openingPowers t ≤ t^792363 from le_rfl) (finrank ℝ E) 100
  have decay : (tower t 796360)⁻¹^(finrank ℝ E*t^100) ≤
      invPower t (10+1)^(finrank ℝ E*t^792484) := by
    refine le_trans ?_ (resonance_decay_at (a := 100) big (scale.large big) (by decide) (by decide))
    exact pow_le_pow_of_le_one (inv_pos.mpr (tower_pos _ _)).le
      (inv_le_one_of_one_le₀ (tower_one _ _)) (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  have size : finrank ℝ ℝ ≤ finrank ℝ E*t^792484 := by
    rw [Module.finrank_self]
    exact Nat.mul_pos dp (pow_pos (by omega) _)
  exact w.card (i := 10) (j := 792484) big s b (arcThreshold_pos big e).le
    (arcThreshold_small big scale.lo) f id safe thin (fun _ => (1:ℝ))
    (fun _ _ => norm_one) scale.max size
    (by decide : 2+(100+792363+19) ≤ 792484) (by decide) (by decide)
    (by decide) deg decay (fun U u V v ne => Or.inr (pairs U u V v ne))

end Sketch
end BGT.Gap.Power.Rotations
