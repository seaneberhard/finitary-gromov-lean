/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LineSlice

/-! Norm bounds restricted to a subspace, including passage to the adjoint of a normal operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.mono (f : SliceNorm P A r) (k : r ≤ w) : SliceNorm P A w :=
  fun x a => (f x a).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.bound (P : Submodule ℝ E) (k : ‖A‖ ≤ r) : SliceNorm P A r :=
  fun x _ => (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.unit (f : SliceNorm P A r) (m : x ∈ P) (n : ‖x‖ = 1) :
    ‖A x‖ ≤ r := (f _ m).trans_eq (by rw [n,mul_one])

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.add (f : SliceNorm P A r) (g : SliceNorm P B w) :
    SliceNorm P (A+B) (r+w) := by
  intro x m
  rw [add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (f x m) (g x m))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.sub (f : SliceNorm P A r) (g : SliceNorm P B w) :
    SliceNorm P (A-B) (r+w) := by
  intro x m
  rw [sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (f x m) (g x m))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.mul (f : SliceNorm P A r) (k : ‖B‖ ≤ w) : SliceNorm P (B*A) (w*r) := by
  intro x m
  rw [mul_apply_eq_comp,mul_assoc]
  exact (B.le_opNorm _).trans (mul_le_mul k (f x m) (norm_nonneg _) ((norm_nonneg _).trans k))

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.on_right (f : SliceNorm P A r) (k : ‖B‖ ≤ w)
    (p : 0 ≤ r) (g : ∀ x ∈ P, B x ∈ P) : SliceNorm P (A*B) (r*w) := by
  intro x m
  rw [mul_apply_eq_comp,mul_assoc]
  exact (f _ (g x m)).trans (mul_le_mul_of_nonneg_left
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))) p)

theorem SliceNorm.flip (f : SliceNorm P A r) (n : adjoint A*A = A*adjoint A) :
    SliceNorm P (adjoint A) r := by
  intro x m
  refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (f x m)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← adjoint_inner_left,← adjoint_inner_left,adjoint_adjoint]
  change ⟪(A*adjoint A) x,x⟫ ≤ ⟪(adjoint A*A) x,x⟫
  rw [n]

end Sketch
end BGT.Gap.Power.Rotations
