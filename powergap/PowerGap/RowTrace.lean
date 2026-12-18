/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCode
public import Mathlib.Algebra.Algebra.Operations

/-! A rank bound for a real matrix, with no symmetry or positivity requirement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable [Fintype I]

theorem row_projected_trace (W : Submodule ℝ (EuclideanSpace ℝ I)) (f : I → W) :
    (∑ i, (f i).val i)^2 ≤
      (finrank ℝ W:ℝ) * ∑ i, ∑ j, ((f i).val j)^2 := by
  let b := stdOrthonormalBasis ℝ W
  have di (i : I) :
      ∑ j, (b j).val i * ⟪b j,f i⟫ = (f i).val i := by
    let g := (EuclideanSpace.proj i).comp (W.subtypeL)
    have q := congrArg g (b.sum_repr' (f i))
    rw [map_sum] at q
    simp only [map_smul, smul_eq_mul] at q
    have z (y : W) : g y = y.val i := rfl
    simpa only [z,mul_comm] using q
  have e := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × Fin (finrank ℝ W)))
    (fun x => (b x.2).val x.1) (fun x => ⟪b x.2,f x.1⟫)
  simp only [Fintype.sum_prod_type,di,OrthonormalBasis.sum_sq_inner_right] at e
  have a : (∑ i, ∑ j, ((b j).val i)^2) = (finrank ℝ W:ℝ) := by
    rw [sum_comm]
    simp only [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe,
      OrthonormalBasis.norm_eq_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [a] at e
  simpa only [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe] using e

theorem row_trace (W : Submodule ℝ (I → ℝ)) (f : I → I → ℝ)
    (mem : ∀ i, f i ∈ W) :
    (∑ i, f i i)^2 ≤ (finrank ℝ W:ℝ) * ∑ i, ∑ j, (f i j)^2 := by
  let g := (EuclideanSpace.equiv I ℝ).symm.toLinearEquiv
  let V := W.map g.toLinearMap
  let F (i : I) : V := ⟨g (f i),Submodule.mem_map_of_mem (mem i)⟩
  have h := row_projected_trace V F
  dsimp only [V] at h
  rw [g.finrank_map_eq] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations
