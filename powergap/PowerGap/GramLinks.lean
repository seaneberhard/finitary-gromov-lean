/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramDual

/-! The dual pairing with any synthesis is bounded by the sum of pair energies. -/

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

def links (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (i : I) (T : (I → D) → ℝ) :=
  ∑ p : {a // a ≠ i} × UnitIndex J K,
    energy (compress (colours b J K p.2) i p.1.val T)

theorem pay_test {x y z : ℝ} (p : 0 ≤ y) (h : x^2 ≤ y*z^2) :
    2*x ≤ 8*y + z^2/8 := by
  by_contra! a
  have u : 0 ≤ 8*y + z^2/8 := by positivity
  nlinarith only [h,pow_lt_pow_left₀ a u (by decide : (2:ℕ) ≠ 0),sq_nonneg (8*y-z^2/8)]

omit [DecidableEq D] in
theorem test_insertions [Nonempty D] (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (T : (I → D) → ℝ) (H : E ⊗[ℝ] Tail i D)
    (a : H ∈ inserts b (tails i D) J K) :
    2*(∑ x, T x*entries b i H x) ≤ 8*links b J K i T + ‖H‖^2/4 := by
  obtain ⟨X,rfl⟩ := a
  have g (p : {a // a ≠ i} × UnitIndex J K) (_ : p ∈ univ) :=
    pay_test (ep _) (test_coordinate b p.2 p.1 (X p) T)
  have k := sum_le_sum g
  simp only [sum_add_distrib,← mul_sum,← sum_div] at k
  rw [sum_comm (s := univ) (t := univ)
    (f := fun (p : {a // a ≠ i} × UnitIndex J K) x => T x*entries b i (insertPair b (tails i D) p.1
      (unitTensor J K p.2) (X p)) x)] at k
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,entries_sum]
  simp only [mul_sum]
  simp only [mul_sum] at k
  refine k.trans (add_le_add ?_ ?_)
  · simp only [links,mul_sum,le_refl]
  have w := tail_mass b s pos small X
  change _ ≤ ‖assemble b (tails i D) J K X‖^2/4
  linarith only [w]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
