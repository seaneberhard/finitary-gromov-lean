/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramOption

/-! The first-slot trace conditions become vanishing contractions at the extra index. -/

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


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

open Function

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem option_update (x : Option I → D) (j : I) (a d : D) :
    update (update x none a) (some j) d ∘ some =
      (splitAt j D).symm (d,fun u => x (some u.val)) := by
  apply (splitAt j D).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · exact update_self _ _ _
  funext i
  change update (update x none a) (some j) d (some i.val) = x (some i.val)
  rw [update_of_ne (by simp [i.prop]),update_of_ne (by simp)]

omit [Fintype I] [DecidableEq D] in
theorem option_trace (j : I) (u : UnitIndex J K) (x : Option I → D) :
    traceAt (colours b J K u) none (some j) (scalars b v) x =
      ⟪unitTensor J K u,reframe (splitAt j D) b v (fun k => x (some k.val))⟫ := by
  rw [traceAt,sum_comm,pair_inner b]
  refine sum_congr rfl fun d _ => ?_
  rw [reframe,pack_at,← b.sum_inner_mul_inner]
  refine sum_congr rfl fun a _ => ?_
  rw [scalars,option_update,update_of_ne (by simp : (none : Option I) ≠ some j),
    update_self,real_inner_comm (v _)]
  rfl

omit [DecidableEq D] [Fintype I] in
theorem scalar_harmonic
    (harm : ∀ j y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    HarmAt b J K (scalars b v) none := by
  intro j ne u x
  cases j with
  | none => exact False.elim (ne rfl)
  | some j =>
    rw [option_trace]
    have m : unitTensor J K u ∈ pairSpace J K := (stdOrthonormalBasis ℝ (pairSpace J K) u).prop
    obtain ⟨⟨a,c,d,e⟩,w⟩ := m
    rw [← w]
    exact harm j _ a c d e

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
