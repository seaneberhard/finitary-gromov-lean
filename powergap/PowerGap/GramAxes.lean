/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCut
public import PowerGap.Spectrum

/-! A basis in which the exceptional projection is a coordinate restriction. -/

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

def Aligned (b : OrthonormalBasis D ℝ E) (q : Finset D) (P : Submodule ℝ E) : Prop :=
  ∀ x, Pᗮ.starProjection (b x) = gate q x • b x

theorem align (P : Submodule ℝ E) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (q : Finset (Fin (finrank ℝ E))),
      Aligned b q P := by
  classical
  obtain ⟨b,v,h⟩ := exists_diagonal Pᗮ.starProjection_isSymmetric
  refine ⟨b,univ.filter (fun i => b i ∈ Pᗮ),fun x => ?_⟩
  simp only [gate,mem_filter,mem_univ,true_and]
  split
  next m => rw [one_smul,starProjection_eq_self_iff]; exact m
  next m =>
    rw [h.eval]
    have z : v x = 0 := by
      by_contra a
      have n : v x • b x ∈ Pᗮ := (h.eval x) ▸ Pᗮ.starProjection_apply_mem (b x)
      have u := Pᗮ.smul_mem (v x)⁻¹ n
      rw [inv_smul_smul₀ a] at u
      exact m u
    rw [z]

theorem Aligned.left (h : Aligned b q P) (x : D) (a : x ∈ q) : b x ∈ Pᗮ := by
  have u := h x
  rw [gate,ite_eq_left a,one_smul,starProjection_eq_self_iff] at u
  exact u

theorem Aligned.right (h : Aligned b q P) (x : D) (a : x ∉ q) : b x ∈ P := by
  have u := h x
  rw [gate,ite_eq_right a,zero_smul,starProjection_apply_eq_zero_iff,orthogonal_orthogonal] at u
  exact u

theorem Aligned.count (h : Aligned b q P) : qᶜ.card ≤ finrank ℝ P := by
  rw [← axis_rank b]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact h.right _ (mem_compl.mp x.prop)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
