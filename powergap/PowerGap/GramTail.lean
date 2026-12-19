/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramEntries
public import PowerGap.GramColours
public import PowerGap.FiberGram

/-! The free coordinates in a pair insertion give a function ignoring its two marked slots. -/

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

def deep (j : {a // a ≠ i}) (X : Tail j D) (x : I → D) :=
  tailEntry j X ((splitAt i D x).2)

omit [DecidableEq D] in
theorem deep_ignores (j : {a // a ≠ i}) (X : Tail j D) :
    Ignores i (deep j X) ∧ Ignores j.val (deep j X) := by
  have e (x : I → D) : deep j X x = ⟪X,tails j D (fun k => x k.val.val)⟫ := rfl
  constructor
  · intro x a
    rw [e,e]
    have p : (fun k : {m : {h // h ≠ i} // m ≠ j} => update x i a k.val.val) =
        fun k => x k.val.val := by funext k; exact update_of_ne k.val.prop _ _
    rw [p]
  intro x a
  rw [e,e]
  have p : (fun k : {m : {h // h ≠ i} // m ≠ j} => update x j.val a k.val.val) =
      fun k => x k.val.val := by
    funext k
    exact update_of_ne (fun h => k.prop (Subtype.ext h)) _ _
  rw [p]

omit [DecidableEq D] in
theorem deep_energy (j : {a // a ≠ i}) (X : Tail j D) :
    energy (deep j X) = (Fintype.card D:ℝ)^2*‖X‖^2 := by
  rw [energy,← (splitAt i D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [deep,Equiv.apply_symm_apply,sum_const,card_univ,nsmul_eq_mul]
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [tailEntry,Equiv.apply_symm_apply,(tails j D).sum_sq_inner_left,sum_const,
    card_univ,nsmul_eq_mul,sq (Fintype.card D:ℝ),mul_assoc]

omit [DecidableEq D] in
theorem insert_coordinates (b : OrthonormalBasis D ℝ E) (v : UnitIndex J K)
    (j : {a // a ≠ i}) (X : Tail j D) (x : I → D) :
    entries b i (insertPair b (tails i D) j (unitTensor J K v) X) x =
      term (colours b J K v) i j.val (deep j X) x := by
  rw [entries,insert_entry,real_inner_smul_left,mul_comm]
  rfl

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
