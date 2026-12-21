/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LineFit

/-! Scalar fits at arbitrary good unit vectors differ by at most twelve times the column error. -/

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

theorem GoodColumns.compare (g : GoodColumns J K Q M w) (s : ScalarList J K)
    (p : 0 ≤ w) (f : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (h : fieldLine J K y ≤ Qᗮ) (v : ‖y‖ = 1)
    (a : LineScalar J K A) (e : A x = (fieldLine J K x).starProjection (M x))
    (b : LineScalar J K B) (l : B y = (fieldLine J K y).starProjection (M y))
    (perp : fieldLine J K y ≤ (fieldLine J K x)ᗮ) : ‖A-B‖ ≤ 6*w := by
  obtain ⟨D,d,i⟩ := g.fit (field_sub f h)
  have k := (norm_sub_le x y).trans_eq (by rw [u,v,one_add_one_eq_two])
  have m := i.trans (mul_le_mul_of_nonneg_left k p)
  have n : ‖(M-D) (y-x)‖ ≤ w*2 := by rw [← neg_sub x y,map_neg,norm_neg]; exact m
  have e₁ : ‖(M-A) x‖ ≤ w := by
    have t := g x f u
    rwa [offLine,starProjection_orthogonal_val,← e,← sub_apply] at t
  have e₂ : ‖(M-B) y‖ ≤ w := by
    have t := g y h v
    rwa [offLine,starProjection_orthogonal_val,← l,← sub_apply] at t
  have r := (LineScalar.norm_at s (a.sub d) u).trans (d.project e l perp m e₂)
  have t := (LineScalar.norm_at s (b.sub d) v).trans (d.project l e (perp_symmetry perp) n e₁)
  have i := norm_sub_le_norm_sub_add_norm_sub A D B
  rw [norm_sub_rev D B] at i
  exact i.trans ((add_le_add r t).trans_eq (by ring))

theorem GoodColumns.across (g : GoodColumns J K Q M w) (s : ScalarList J K)
    (p : 0 ≤ w) (dim : 4*finrank ℝ Q+8 < finrank ℝ E)
    (f : fieldLine J K x ≤ Qᗮ) (u : ‖x‖ = 1)
    (h : fieldLine J K y ≤ Qᗮ) (v : ‖y‖ = 1)
    (a : LineScalar J K A) (e : A x = (fieldLine J K x).starProjection (M x))
    (b : LineScalar J K B) (l : B y = (fieldLine J K y).starProjection (M y)) :
    ‖A-B‖ ≤ 12*w := by
  let F := forbidden J K Q
  let L := fieldLine J K x ⊔ fieldLine J K y
  have r := (add_rank_bound F L).trans (Nat.add_le_add (forbidden_rank J K Q)
    ((add_rank_bound _ _).trans (Nat.add_le_add (line_rank_le J K x) (line_rank_le J K y))))
  obtain ⟨z,c,n⟩ := perp_unit (r.trans_lt dim)
  have t := field_free s (orthogonal_le (show F ≤ F ⊔ L from le_sup_left) c)
  have i := orthogonal_le (show L ≤ F ⊔ L from le_sup_right) c
  obtain ⟨C,d,j,_⟩ := g.at_unit t n
  have r₁ := g.compare s p f u t n a e d j (field_orthogonal s
    (orthogonal_le (show fieldLine J K x ≤ L from le_sup_left) i))
  have r₂ := g.compare s p h v t n b l d j (field_orthogonal s
    (orthogonal_le (show fieldLine J K y ≤ L from le_sup_right) i))
  rw [norm_sub_rev] at r₂
  exact (norm_sub_le_norm_sub_add_norm_sub A C B).trans ((add_le_add r₁ r₂).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations
