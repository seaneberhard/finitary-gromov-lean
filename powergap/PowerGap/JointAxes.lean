/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import PowerGap.CosineDegree

/-! Choose a common orthonormal eigenbasis. Zero joint eigenspaces contribute no indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

theorem common_axes (a : X.toLinearMap.IsSymmetric) (b : Y.toLinearMap.IsSymmetric)
    (c : Commute X Y) :
    ∃ (d : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (r s : Fin (finrank ℝ E) → ℝ),
      Diagonal d X r ∧ Diagonal d Y s := by
  let V := fun i : ℝ × ℝ =>
    Module.End.eigenspace X.toLinearMap i.2 ⊓ Module.End.eigenspace Y.toLinearMap i.1
  have comm : Commute X.toLinearMap Y.toLinearMap := by
    ext x
    change (X*Y) x = (Y*X) x
    rw [c.eq]
  have h : DirectSum.IsInternal V := a.directSum_isInternal_of_commute b comm
  have o := a.orthogonalFamily_eigenspace_inf_eigenspace b
  let A := Σ i, Fin (finrank ℝ (V i))
  let e := fun i => stdOrthonormalBasis ℝ (V i)
  let w : Basis A ℝ E := h.collectedBasis (fun i => (e i).toBasis)
  let : Fintype A := FiniteDimensional.fintypeBasisIndex w
  have u : Orthonormal ℝ w := by
    exact h.collectedBasis_orthonormal o (fun i => by simp)
  let d := w.toOrthonormalBasis u
  let φ : A ≃ Fin (finrank ℝ E) := Fintype.equivFinOfCardEq (finrank_eq_card_basis w).symm
  have p (i : Fin (finrank ℝ E)) : d.reindex φ i ∈ V (φ.symm i).1 := by
    simp only [d,OrthonormalBasis.coe_reindex,Function.comp_apply]
    simp [w,h.collectedBasis_coe]
  refine ⟨d.reindex φ,fun i => (φ.symm i).1.2,fun i => (φ.symm i).1.1,
    ⟨a,fun i => Module.End.mem_eigenspace_iff.mp (p i).1⟩,
    ⟨b,fun i => Module.End.mem_eigenspace_iff.mp (p i).2⟩⟩

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
