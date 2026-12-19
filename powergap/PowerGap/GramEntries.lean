/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramAxes
public import PowerGap.RegroupSlot

/-! Coordinate arrays of a tensor with any chosen slot distinguished. -/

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

def entries (b : OrthonormalBasis D ℝ E) (i : I) (T : E ⊗[ℝ] Tail i D) (x : I → D) :=
  ⟪mat T (tails i D (splitAt i D x).2),b (x i)⟫

omit [DecidableEq D] in
theorem entries_energy (b : OrthonormalBasis D ℝ E) (i : I) (T : E ⊗[ℝ] Tail i D) :
    energy (entries b i T) = ‖T‖^2 := by
  rw [pair_norm (tails i D),energy,← (splitAt i D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  have g (a : D) (z : {j // j ≠ i} → D) : (splitAt i D).symm (a,z) i = a :=
    congrArg Prod.fst ((splitAt i D).apply_symm_apply (a,z))
  simp only [entries,g,Equiv.apply_symm_apply,b.sum_sq_inner_left]

omit [DecidableEq D] in
theorem entries_sub (b : OrthonormalBasis D ℝ E) (i : I)
    (T U : E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (T-U) x = entries b i T x - entries b i U x := by
  rw [entries,map_sub,sub_apply,inner_sub_left]; rfl

omit [DecidableEq D] in
theorem entries_sum (b : OrthonormalBasis D ℝ E) (i : I) {A : Type} [Fintype A]
    (T : A → E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (∑ a, T a) x = ∑ a, entries b i (T a) x := by
  simp only [entries,map_sum,sum_apply,sum_inner]

theorem masked_entry (h : Aligned b q P) (T : E ⊗[ℝ] Tail i D) (x : I → D) :
    entries b i (firstOp Pᗮ.starProjection T) x = gate q (x i)*entries b i T x := by
  have e (v : E) : ⟪Pᗮ.starProjection v,b (x i)⟫ = ⟪v,Pᗮ.starProjection (b (x i))⟫ :=
    Pᗮ.starProjection_isSymmetric _ _
  rw [entries,first_apply,e,h,real_inner_smul_right]; rfl

omit [DecidableEq D] in
theorem entries_focus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    (i : I) (T : F) (x : I → D) :
    entries b i (focusAt b c i T) x = ⟪T,c x⟫ := by
  rw [← (focusAt b c i).inner_map_map T _,focus_basis]
  rw [entries,mat_inner]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
