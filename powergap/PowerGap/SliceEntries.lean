/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceNormal

/-! Bilinear bounds on one corner of an operator. Right composition keeps the two errors separate. -/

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

def CornerEntry (P : Submodule ℝ E) (M : E →L[ℝ] E) (r : ℝ) :=
  ∀ x ∈ P, ∀ y ∈ P, |⟪M x,y⟫| ≤ r*‖x‖*‖y‖

omit [FiniteDimensional ℝ E] in
theorem CornerEntry.unit (f : CornerEntry P M w) (a : x ∈ P) (b : y ∈ P)
    (u : ‖x‖ = 1) (v : ‖y‖ = 1) : |⟪M x,y⟫| ≤ w :=
  (f _ a _ b).trans_eq (by rw [u,v,mul_one,mul_one])

omit [FiniteDimensional ℝ E] in
theorem CornerEntry.mono (f : CornerEntry P M w) (m : w ≤ r) : CornerEntry P M r :=
  fun _ a _ b => (f _ a _ b).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right m (norm_nonneg _)) (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem CornerEntry.add (a : CornerEntry P A r) (b : CornerEntry P B w) :
    CornerEntry P (A+B) (r+w) := by
  intro x m y n
  rw [add_apply,inner_add_left,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (a _ m _ n) (b _ m _ n))

omit [FiniteDimensional ℝ E] in
theorem CornerEntry.sub (a : CornerEntry P A r) (b : CornerEntry P B w) :
    CornerEntry P (A-B) (r+w) := by
  intro x m y n
  rw [sub_apply,inner_sub_left,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (a _ m _ n) (b _ m _ n))

theorem CornerEntry.product (a : SliceNorm P (adjoint A) r) (b : SliceNorm P B w) :
    CornerEntry P (A*B) (r*w) := by
  intro x m y n
  rw [mul_apply_eq_comp,← adjoint_inner_right]
  have p := b x m
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul p (a y n)
    (norm_nonneg _) ((norm_nonneg _).trans p)).trans_eq (by ring))

variable {q : ℝ}

theorem CornerEntry.right (f : CornerEntry P A q) (pq : 0 ≤ q)
    (a : SliceNorm P (adjoint A) r) (b : SliceNorm P (B-C) w)
    (c : ‖C‖ ≤ h) (g : ∀ x ∈ P, C x ∈ P) : CornerEntry P (A*B) (r*w + q*h) := by
  have k : CornerEntry P (A*C) (q*h) := by
    intro x m y n
    rw [mul_apply_eq_comp,mul_assoc q]
    exact (f _ (g x m) _ n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((SliceNorm.bound P c) x m) pq) (norm_nonneg _))
  have i := (CornerEntry.product a b).add k
  rwa [mul_sub,sub_add_cancel] at i

end Sketch
end BGT.Gap.Power.Rotations
