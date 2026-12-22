/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BridgeMean
public import PowerGap.BridgeResonance
public import PowerGap.RotationMean

/-! From a biased mean to a relative rotation whose short powers all have small scalar bias. -/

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
  {t e i : ℕ} {D f : Finset (Rot E)}

theorem bridge_pair (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (s : ScalarList J K) (b : NoStart t e D J)
    (safe : SafeFamily t D J f id) (low : ∀ U ∈ f, ∀ V ∈ f, U ≠ V → bias J (U⁻¹*V) < 1/50)
    (ne : f.Nonempty) (hi : invPower t i ≤ meanScore f) (cap : i+1 ≤ 732016)
    (size : t^(i+1)*(t^(i+1)*(2^(finrank ℝ E*t^792488)+1)^(t^(i+1))) ≤ f.card) :
    ∃ U ∈ f, ∃ V ∈ f, invPower t (i+1) ≤ |tau (op (U⁻¹*V))| ∧ RawOpening t J (U⁻¹*V) := by
  have fwd := invPower_gain big (show i < i+1 by omega) (by norm_num : (9:ℝ) ≤ 6000001)
  have eps : 8*(((t^(i+1):ℕ):ℝ))⁻¹ < meanScore f := by
    change 8*invPower t (i+1) < _
    linarith only [fwd,invPower_pos big (i+1),hi]
  obtain ⟨u,sub,many,high⟩ := rich_clique ne (pow_pos (by omega : 0 < t) _)
    (fun U _ => point_unit U) (mean_id f) eps size
  have dyn : SafeFamily t D J u id := fun U h V k => safe U (sub h) V (sub k)
  have thin : ThinFamily u id J := by
    intro U h V k ne
    have w := SafePair.first (dyn U h V k) 1 ((by decide : 1 ≤ 2).trans (openingPowers_two big))
    rw [pow_one] at w
    exact Early.small b w (arcThreshold_pos big e).le (arcThreshold_small big scale.lo)
      (low U (sub h) V (sub k) ne)
  by_contra! absent
  apply many.not_ge
  apply resonant_limit big scale s b dyn thin
  intro U h V k ne
  have z := high U h V k ne
  rw [point,point,frame_pair] at z
  have l : invPower t (i+1) ≤ |tau (op (U⁻¹*V))| := by
    apply le_trans _ (le_abs_self _)
    change meanScore f/8 < _ at z
    linarith only [z,fwd,hi,invPower_pos big (i+1)]
  exact (SafePair.start_or_high (dyn U h V k) big b ((invPower_mono big cap).trans l)).resolve_left
    (absent U (sub h) V (sub k) l)

end Sketch
end BGT.Gap.Power.Rotations
