/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramTrim

/-! The error of an insertion approximation after screening every coordinate. -/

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

def shadow (q : Finset D) (T : (I → D) → ℝ) (x : I → D) := mask q x*T x

omit [Fintype D] in
theorem overlap (q : Finset D) (T : (I → D) → ℝ) (i : I) (x : I → D) :
    shadow q T x * gate q (x i) = shadow q T x := by
  rw [shadow,mask_first q i]
  by_cases h : x i ∈ q <;> simp [gate,h]

theorem shadow_step (h : Aligned b q (forbidden J K Q)) (T : E ⊗[ℝ] Tail i D)
    (x : I → D) :
    (shadow q (entries b i T) x)^2 ≤ (entries b i (firstOp Qᗮ.starProjection T) x)^2 := by
  by_cases k : x i ∈ q
  · have le : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
    have w : Qᗮ.starProjection (b (x i)) = b (x i) :=
      starProjection_eq_self_iff.mpr (orthogonal_le le (h.left _ k))
    have y (v : E) : ⟪Qᗮ.starProjection v,b (x i)⟫ = ⟪v,Qᗮ.starProjection (b (x i))⟫ :=
      Qᗮ.starProjection_isSymmetric _ _
    rw [entries,first_apply,y,w,shadow,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (mask_abs _ _))
  rw [shadow,mask_first q i,gate,ite_eq_right k,zero_mul,zero_mul]
  simpa using sq_nonneg (entries b i (firstOp Qᗮ.starProjection T) x)

theorem shadow_error (h : Aligned b q (forbidden J K Q))
    (T H G : E ⊗[ℝ] Tail i D)
    (eq : ∀ x, entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x =
        mask q x * entries b i H x) :
    energy (fun x => shadow q (entries b i T) x -
      entries b i (firstOp (forbidden J K Q)ᗮ.starProjection G) x) ≤
      ‖firstOp Qᗮ.starProjection (T-H)‖^2 := by
  rw [← entries_energy b]
  refine sum_le_sum fun x _ => ?_
  simp only [eq,shadow,← mul_sub,← entries_sub]
  exact shadow_step h (T-H) x

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
