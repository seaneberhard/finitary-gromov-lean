/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramTail
public import PowerGap.PairAssembly

/-! Restrict all tail coordinates before projecting the first slot. No invariance assumption is made on the basis. -/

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

open Function

variable {j : {a // a ≠ i}}

def trim (q : Finset D) (j : I) (X : Tail j D) :=
  ∑ z, (mask q z * ⟪X,tails j D z⟫) • tails j D z

theorem trim_at (q : Finset D) (j : I) (X : Tail j D) (z : {a // a ≠ j} → D) :
    ⟪trim q j X,tails j D z⟫ = mask q z * ⟪X,tails j D z⟫ := by
  simp [trim,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

omit [Fintype D] in
theorem mask_first (q : Finset D) (i : I) (x : I → D) :
    mask q x = gate q (x i)*mask q (splitAt i D x).2 := by
  unfold mask
  rw [← mul_prod_erase _ _ (mem_univ i),prod_subtype _ (p := fun k => k ≠ i) (by simp)]
  rfl

theorem trim_entry (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (v : UnitIndex J K) (j : {a // a ≠ i}) (X : Tail j D) (x : I → D) :
    gate q (x i)*entries b i (insertPair b (tails i D) j (unitTensor J K v) (trim q j X)) x =
      mask q x*entries b i (insertPair b (tails i D) j (unitTensor J K v) X) x := by
  rw [insert_coordinates,insert_coordinates,term,term,deep,tailEntry,trim_at,mask_first q i x,
    mask_first q j,deep,tailEntry]
  let y := (splitAt i D x).2
  change _ = gate q (x i)*(gate q (x j.val) * mask q (splitAt j D y).2)*_
  have a := on_block s h v (x i) (x j.val)
  calc
    _ = (gate q (x i)*colours b J K v (x i) (x j.val))*
        (mask q (splitAt j D y).2 * ⟪X,tails j D (splitAt j D y).2⟫) := by rw [mul_assoc]
    _ = _ := by rw [← a]; unfold y; ring

theorem trim_insertions (s : ScalarList J K) (h : Aligned b q (forbidden J K Q))
    (H : E ⊗[ℝ] Tail i D) (a : H ∈ inserts b (tails i D) J K) :
    ∃ G ∈ inserts b (tails i D) J K, ∀ x,
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * entries b i H x := by
  obtain ⟨X,rfl⟩ := a
  let Y : Pieces {a // a ≠ i} D J K := fun p => trim q p.1 (X p)
  refine ⟨_,⟨Y,rfl⟩,fun x => ?_⟩
  rw [masked_entry h]
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,entries_sum,mul_sum]
  exact sum_congr rfl fun p _ => trim_entry s h p.2 p.1 (X p) x

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
