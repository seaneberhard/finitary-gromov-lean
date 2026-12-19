/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramTail
public import PowerGap.SlotRank

/-! Dual estimates for the individual terms and the sum of squared tail norms. -/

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

omit [DecidableEq D] in
theorem test_coordinate [Nonempty D] (b : OrthonormalBasis D ℝ E) (v : UnitIndex J K)
    (j : {a // a ≠ i}) (X : Tail j D) (T : (I → D) → ℝ) :
    (∑ x, T x*entries b i (insertPair b (tails i D) j (unitTensor J K v) X) x)^2 ≤
      energy (compress (colours b J K v) i j.val T)*‖X‖^2 := by
  let M := colours b J K v
  let d : ℝ := Fintype.card D
  have a : 0 < d := by unfold d; positivity
  obtain ⟨u,w⟩ := deep_ignores j X
  have z := trace_dual (Ne.symm j.prop) u w T M
  have q := sum_mul_sq_le_sq_mul_sq univ (traceAt M i j.val T) (deep j X)
  rw [← z] at q
  change (d^2*_)^2 ≤ energy (traceAt M i j.val T)*energy (deep j X) at q
  rw [mul_pow,deep_energy] at q
  simp only [insert_coordinates,compress_energy]
  apply le_of_mul_le_mul_left _ (show 0 < (d^2)^2 by positivity)
  refine q.trans_eq ?_
  change _ * (d^2*‖X‖^2) = _ * (_ / d^2 * ‖X‖^2)
  field_simp
  exact mul_comm _ _

omit [DecidableEq D] in
theorem tail_mass (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card ({a // a ≠ i} × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (X : Pieces {a // a ≠ i} D J K) :
    (∑ p, ‖X p‖^2) ≤ 2*‖assemble b (tails i D) J K X‖^2 := by
  let V := fun p : {a // a ≠ i} × UnitIndex J K =>
    insertPair b (tails i D) p.1 (unitTensor J K p.2) (X p)
  have n (p) : ‖V p‖ = ‖X p‖ := by unfold V; rw [insert_norm,unit_norm,mul_one]
  have z := square_energy (X := V) (by positivity) small
    (fun p q h => by rw [n,n]; exact piece_cross b _ s X p q h)
  simp only [n] at z
  exact z

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
