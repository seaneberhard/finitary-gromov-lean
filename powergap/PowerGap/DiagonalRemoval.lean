/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalEstimate
public import PowerGap.TierRemoval

/-! Apply the smaller-order exclusion before contracting the two omitted slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {u : ℕ} {ε : ℝ}

set_option maxHeartbeats 500000 in
theorem DiagonalLift.removal [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : DiagonalLift I W D) (c : OrthonormalBasis (W → D) ℝ F)
    (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (ord : Fintype.card W ≤ t^(u+1)) (i : I) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (T : F) (norm : ‖T‖ ≤ 1)
    (fix : ∀ V ∈ relatives l U, ‖T - liftRot b c V T‖ ≤ ε) :
    energy (shadow q (f.contract q (fun x => ⟪T,c x⟫))) ≤ 8*links b J K i (shadow q (f.contract q (fun x => ⟪T,c x⟫)))
      + (Fintype.card D:ℝ)^2 * (tower t 582100)⁻¹ := by
  obtain ⟨pos,sm,size,_⟩ := tier_space tier.bound a ord (f.inc i) rank
  obtain ⟨_,small,_,room⟩ := tier_space tier.bound a
    ((Fintype.card_le_of_injective f.inc f.inj).trans ord) i rank
  let d := tails (f.inc i) D
  have move : InPlace b d l U (focusAt b c (f.inc i) T) ε := by
    intro V v
    unfold d
    rw [← focus_rotate, ← map_sub,LinearIsometryEquiv.norm_map]
    exact fix V v
  have w : ‖focusAt b c (f.inc i) T‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨H,hH,e⟩ := tier_fit b d a tier.prev ((Fintype.card_subtype_le _).trans ord) tier.cap tier.pos
    (inserts_stable b d a.left a.right) (fun _ => inserts_orth b d)
    (tier_protected b d tier.bound a.units pos sm big tier.room size) captures w move
  have z := (f.estimate a.units good pos small room (focusAt b c (f.inc i) T) H hH).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (sq_nonneg _)))
  rwa [show entries b (f.inc i) (focusAt b c (f.inc i) T) = fun x => ⟪T,c x⟫ from funext (entries_focus b c (f.inc i) T)] at z


end CutGram

end Sketch
end BGT.Gap.Power.Rotations
