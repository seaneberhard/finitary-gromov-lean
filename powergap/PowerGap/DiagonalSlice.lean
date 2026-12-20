/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalPiece

/-! The sum of diagonal restrictions of pair insertions is a projected sum of pair insertions. -/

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

namespace DiagonalLift

variable (f : DiagonalLift I W D)

def contract (q : Finset D) (T : (W → D) → ℝ) (x : I → D) :=
  ∑ a ∈ qᶜ, T (f.fill a x)

theorem slice [Nonempty D] (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (a : D) (bad : a ∉ q) (H : E ⊗[ℝ] Tail (f.inc i) D)
    (u : H ∈ inserts b (tails (f.inc i) D) J K) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x*entries b (f.inc i) H (f.fill a x) := by
  obtain ⟨X,rfl⟩ := u
  choose Y m r using (fun p => f.slice_piece s h a bad p (X p))
  refine ⟨∑ p, Y p,Submodule.sum_mem _ (fun p _ => m p),fun x => ?_⟩
  rw [masked_entry h]
  simp_rw [masked_entry h] at r
  simp only [entries_sum,assemble,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  exact sum_congr rfl fun p _ => r p x

theorem contracted [Nonempty D] (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (H : E ⊗[ℝ] Tail (f.inc i) D)
    (u : H ∈ inserts b (tails (f.inc i) D) J K) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x*f.contract q (entries b (f.inc i) H) x := by
  choose Y m r using (fun a : ↥(qᶜ : Finset D) => f.slice s h a.val (mem_compl.mp a.prop) H u)
  refine ⟨∑ a, Y a,Submodule.sum_mem _ (fun a _ => m a),fun x => ?_⟩
  rw [contract,← sum_attach qᶜ]
  rw [masked_entry h]
  simp_rw [masked_entry h] at r
  simp only [entries_sum,mul_sum,attach_eq_univ]
  exact sum_congr rfl fun p _ => r p x

end DiagonalLift

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
