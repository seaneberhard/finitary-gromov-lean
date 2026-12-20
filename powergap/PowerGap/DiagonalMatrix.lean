/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalRows
public import PowerGap.DiagonalSlice
public import PowerGap.SteadyMask
public import PowerGap.GramCovariance

/-! The covariance traced against the exceptional projection is the covariance of the restricted tensor. -/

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

variable {s : Finset I} {T : (I → D) → ℝ}

omit [Fintype I] [Fintype D] in
theorem gate_move (hi : i ∈ s) (w : Finset D) (T : (I → D) → ℝ)
    (x : ↥(s.erase i) → D) (a : D) (z : Vacant s → D) :
    layout (s.erase i) (slotGate w i T) x ((back D hi).symm (a,z)) =
      gate w a * layout s T ((peel D hi).symm (a,x)) z := by
  rw [move_layout hi,(peel D hi).apply_symm_apply]
  let y := (back D hi).symm (a,z)
  have e := (splitSet (s.erase i) D).apply_symm_apply (x,y)
  have p : (splitSet (s.erase i) D).symm (x,y) i = a :=
    (congrArg (fun v => v.2 ⟨i,notMem_erase _ _⟩) e).trans
      (congrArg Prod.fst ((back D hi).apply_symm_apply (a,z)))
  rw [layout,slotGate]
  rw [show (splitSet (s.erase i) D).symm (x,(back D hi).symm (a,z)) i = a from p]
  rfl

theorem gate_pair (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ)
    (x y : ↥(s.erase i) → D) :
    pair (layout (s.erase i) (slotGate qᶜ i T)) (layout (s.erase i) (slotGate qᶜ i T)) x y =
      ∑ a ∈ qᶜ, pair (layout s T) (layout s T)
        ((peel D hi).symm (a,x)) ((peel D hi).symm (a,y)) := by
  rw [pair,← (back D hi).symm.sum_comp,Fintype.sum_prod_type]
  conv_rhs => rw [show qᶜ = univ.filter (fun a => a ∉ q) from by ext; simp]
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases v : a ∈ q
  · simp [gate_move hi,gate,v]
  simp [gate_move hi,gate,v,pair]

theorem diagonal_reduced (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ) :
    (diagonalRows D hi).contract q (reduced s T) =
      reduced (s.erase i) (slotGate qᶜ i T) := by
  funext x
  exact (gate_pair hi q T (x ∘ Sum.inl) (x ∘ Sum.inr)).symm

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
