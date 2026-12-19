/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramSpace

/-! Control from the pair tests at an arbitrary slot of a nearly invariant tensor. -/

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


set_option exponentiation.threshold 1200000

variable {t n h : ℕ} {big : 600001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

theorem removal [Nonempty D] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
    (a : Ready big n h l U J K)
    (ord : Fintype.card I ≤ t^15000) (i : I) (rank : finrank ℝ Q ≤ t^199100)
    (good : Aligned b q (forbidden J K Q))
    (captures : Captures (relatives l U) _root_.id (t^199100)
      (scalarTrack t n h*tower t 114150) (tower t 114030)⁻¹ Q)
    (T : F) (norm : ‖T‖ ≤ 1)
    (fix : ∀ V ∈ relatives l U, ‖T - liftRot b c V T‖ ≤ scalarTrack t n h*tower t 114149) :
    energy (shadow q (fun x => ⟪T,c x⟫)) ≤ 8*links b J K i (shadow q (fun x => ⟪T,c x⟫))
      + (tower t 19000)⁻¹ := by
  obtain ⟨pos,small,size,room⟩ := space a ord i rank
  let d := tails i D
  have move : InPlace b d l U (focusAt b c i T) (scalarTrack t n h*tower t 114149) := by
    intro V v
    unfold d
    rw [← focus_rotate, ← map_sub,LinearIsometryEquiv.norm_map]
    exact fix V v
  have w : ‖focusAt b c i T‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨H,hH,e⟩ := good_fit b d a ((Fintype.card_subtype_le _).trans ord)
    (inserts_stable b d a.left a.right) (fun _ => inserts_orth b d)
    (assembly_protected b d a.units pos small big a.rank size) captures w move
  have z := (masked_estimate a.units good pos small room (focusAt b c i T) H hH).trans
    (add_le_add le_rfl e)
  rwa [show entries b i (focusAt b c i T) = fun x => ⟪T,c x⟫ from funext (entries_focus b c i T)] at z

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
