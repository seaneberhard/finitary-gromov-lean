/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierFit
public import PowerGap.TierSpace

/-! Input to the next order and the corresponding one-slot removal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 25000000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

structure Tier (b : OrthonormalBasis D ℝ E) {l : Finset A}
    {U : A → Rot E} {J K : E →L[ℝ] E} (_a : Ready big n h l U J K)
    (u : ℕ) (ε : ℝ) : Prop where
  low : 3 ≤ u
  bound : u ≤ 582050
  room : t^((splitSize t (finrank ℝ E))+u+50) ≤ finrank ℝ E
  pos : 0 ≤ ε
  cap : tower t 700000*ε ≤ blockTrack t n h*tower t 1164960
  prev : Reject b l U J K (t^(u+1)) (tower t 700000*ε)

variable {u : ℕ} {ε : ℝ}

theorem tier_removal [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
    (a : Ready big n h l U J K)
    (tier : Tier b a u ε) (ord : Fintype.card I ≤ t^(u+1)) (i : I) (rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)))
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t n h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (T : F) (norm : ‖T‖ ≤ 1)
    (fix : ∀ V ∈ relatives l U, ‖T - liftRot b c V T‖ ≤ ε) :
    energy (shadow q (fun x => ⟪T,c x⟫)) ≤ 8*links b J K i (shadow q (fun x => ⟪T,c x⟫))
      + (tower t 582100)⁻¹ := by
  obtain ⟨pos,small,size,room⟩ := tier_space tier.bound a ord i rank
  let d := tails i D
  have move : InPlace b d l U (focusAt b c i T) ε := by
    intro V v
    unfold d
    rw [← focus_rotate, ← map_sub,LinearIsometryEquiv.norm_map]
    exact fix V v
  have w : ‖focusAt b c i T‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨H,hH,e⟩ := tier_fit b d a tier.prev ((Fintype.card_subtype_le _).trans ord) tier.cap tier.pos
    (inserts_stable b d a.left a.right) (fun _ => inserts_orth b d)
    (tier_protected b d tier.bound a.units pos small big tier.room size) captures w move
  have z := (masked_estimate a.units good pos small room (focusAt b c i T) H hH).trans
    (add_le_add le_rfl e)
  rwa [show entries b i (focusAt b c i T) = fun x => ⟪T,c x⟫ from funext (entries_focus b c i T)] at z

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
