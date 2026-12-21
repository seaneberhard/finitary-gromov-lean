/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceControl
public import PowerGap.PlaneSwitch

/-! A common test vector fixes the scalar on all rotations in a conjugacy orbit. -/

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

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem line_of_scale (J K : E →L[ℝ] E) (u : ℂ) : LineScalar J K (scaleMatrix J u) :=
  ⟨u.re,u.im,0,0,by simp [scaleMatrix]⟩

omit [Nontrivial E] in
theorem NearOn.compare_scale (p : NearOn U (scaleMatrix J u) s w)
    (f : SliceNorm Qᗮ (op U-scaleMatrix J v) w)
    (a : ScalarList J K) (dim : s + finrank ℝ Q < finrank ℝ E) :
    ‖scaleMatrix J v-scaleMatrix J u‖ ≤ 2*w := by
  obtain ⟨P,b,y⟩ := p
  obtain ⟨x,e,n⟩ := perp_unit ((add_rank_bound P Q).trans_lt
    ((Nat.add_le_add_right b _).trans_lt dim))
  have d := y x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) e)
  have t := f.unit (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) e) n
  refine (LineScalar.norm_at a ((line_of_scale J K v).sub (line_of_scale J K u)) n).trans ?_
  rw [sub_apply,op_apply,norm_sub_rev] at t
  rw [n,mul_one] at d
  rw [sub_apply,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add t d)

omit [Nontrivial E] in
theorem NearOn.align_scale (p : NearOn U (scaleMatrix J u) s w)
    (f : SliceNorm Qᗮ (op U-scaleMatrix J v) w)
    (a : ScalarList J K) (dim : s + finrank ℝ Q < finrank ℝ E) :
    SliceNorm Qᗮ (op U-scaleMatrix J u) (3*w) := by
  have e := f.add (SliceNorm.bound Qᗮ (p.compare_scale f a dim))
  rwa [sub_add_sub_cancel,show w+2*w=3*w by ring] at e

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem SliceFit.shift (p : SliceFit P J U u h w) :
    SliceNorm P (op U-scaleMatrix J (1+u)) w := by
  have e : scaleMatrix J (1+u) = 1+scaleMatrix J u := by
    simp [scaleMatrix,add_smul,add_assoc]
  rw [e,← sub_sub]
  exact p.action

end Sketch
end BGT.Gap.Power.Rotations
