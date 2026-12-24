/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndCircleDeficit
public import PowerGap.TightEndConjugateMoments
public import PowerGap.TightEndLineFit

/-! Scalar fits at arbitrary good unit vectors differ by at most twelve times the column error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! One scalar works on the complement of the whole forbidden subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

def SliceNorm (P : Submodule ℝ E) (M : E →L[ℝ] E) (w : ℝ) : Prop :=
  ∀ x ∈ P, ‖M x‖ ≤ w*‖x‖

omit [FiniteDimensional ℝ E] in
theorem SliceNorm.of_unit (f : ∀ x ∈ P, ‖x‖ = 1 → ‖M x‖ ≤ w) :
    SliceNorm P M w := by
  intro x g
  by_cases z : x = 0
  · simp [z]
  have p := norm_pos_iff.mpr z
  have l := f _ (P.smul_mem ‖x‖⁻¹ g) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne'])
  rwa [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_eq_div,
    div_le_iff₀ p] at l

theorem field_in_slice (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ) :
    x ∈ (forbidden J K Q)ᗮ := by
  have u := perp_symmetry f
  have a (y) (hy : y ∈ Q) := fieldLine_le.mp (field_orthogonal s (u hy))
  have v : forbidden J K Q ≤ (fieldLine J K x)ᗮ := by
    refine sup_le (sup_le u ?_) (sup_le ?_ ?_)
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.1
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.2.1
    · rintro _ ⟨y,hy,rfl⟩
      exact (a y hy).2.2.2
  exact perp_symmetry v (fieldLine_self _ _ _)

theorem GoodColumns.scalar (g : GoodColumns J K Q M w) (s : ScalarList J K)
    (p : 0 ≤ w) (dim : 4*finrank ℝ Q+8 < finrank ℝ E) :
    ∃ A, LineScalar J K A ∧ ‖A‖ ≤ ‖M‖ ∧ SliceNorm (forbidden J K Q)ᗮ (M-A) (13*w) := by
  obtain ⟨x,f,u⟩ := perp_unit ((forbidden_rank J K Q).trans_lt (by omega))
  obtain ⟨A,a,e,_⟩ := g.at_unit (field_free s f) u
  refine ⟨A,a,(a.norm_at s u).trans ?_,SliceNorm.of_unit ?_⟩
  · rw [e]
    exact ((fieldLine J K x).norm_starProjection_apply_le _).trans
      ((M.le_opNorm _).trans_eq (by rw [u,mul_one]))
  intro y m n
  obtain ⟨B,b,l,i⟩ := g.at_unit (field_free s m) n
  have k := g.across s p dim (field_free s f) u (field_free s m) n a e b l
  rw [norm_sub_rev] at k
  have t := (B-A).le_opNorm y
  rw [n,mul_one] at t
  rw [← sub_add_sub_cancel M B A,add_apply]
  exact (norm_add_le _ _).trans ((add_le_add i (t.trans k)).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Norm bounds restricted to a subspace, including passage to the adjoint of a normal operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Averaging with the first imaginary unit removes the two transverse quaternionic coefficients. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

theorem averaged_slice (j : Imaginary J) (st : ∀ x ∈ P, J x ∈ P)
    (f : SliceNorm P M w) (p : 0 ≤ w) :
    SliceNorm P ((1/2:ℝ) • plusConj J M) w := by
  have a := f.on_right j.norm p st
  have l : ‖adjoint J‖ ≤ 1 := (adjoint.norm_map _).le.trans j.norm
  have i := f.add (a.mul l)
  rw [one_mul,mul_one,← mul_assoc] at i
  intro x m
  rw [smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact (mul_le_mul_of_nonneg_left (i x m) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem averaged_norm (j : Imaginary J) (M : E →L[ℝ] E) :
    ‖(1/2:ℝ) • plusConj J M‖ ≤ ‖M‖ := by
  have l : ‖adjoint J‖ ≤ 1 := (adjoint.norm_map _).le.trans j.norm
  have a := (norm_mul_le (adjoint J) M).trans
    (mul_le_mul_of_nonneg_right l (norm_nonneg _))
  have b := (norm_mul_le (adjoint J*M) J).trans
    (mul_le_mul a j.norm (norm_nonneg _) (by positivity))
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),plusConj]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl b))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem plus_fixed (j : Imaginary J) (m : J*M = M*J) :
    plusConj J M = M+M := by
  rw [plusConj,mul_assoc,← m,← mul_assoc,j.gram,one_mul]

theorem plus_reject (j : Imaginary J) (m : M*J = -(J*M)) :
    plusConj J M = 0 := by
  rw [plusConj,mul_assoc,m,mul_neg,← mul_assoc,j.gram,one_mul,add_neg_cancel]

theorem averaged_scale (j : Imaginary J) (m : K*J = -(J*K)) (a b c d : ℝ) :
    (1/2:ℝ) • plusConj J (a • (1:E →L[ℝ] E) + b • J + c • K + d • (J*K)) =
      scaleMatrix J ⟨a,b⟩ := by
  have h (X Y : E →L[ℝ] E) :
      plusConj J (X+Y) = plusConj J X + plusConj J Y := by
    rw [plusConj,plusConj,plusConj,mul_add,add_mul]
    abel
  have v (X : E →L[ℝ] E) (q : ℝ) : plusConj J (q • X) = q • plusConj J X := by
    rw [plusConj,plusConj,mul_smul_comm,smul_mul_assoc,smul_add]
  have anti : J*K*J = -(J*(J*K)) := by rw [mul_assoc,m,mul_neg]
  rw [h,h,h,v,v,v,v,plus_fixed j (show J*1 = 1*J by simp),plus_fixed j rfl,
    plus_reject j m,plus_reject j anti]
  change _ = a • (1:E →L[ℝ] E) + b • J
  module

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Scalar approximation by a linear combination of the identity and the first imaginary unit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

theorem GoodColumns.complex_fit (f : GoodColumns J K Q M w) (s : ScalarList J K)
    (p : 0 ≤ w) (dim : 4*finrank ℝ Q+8 < finrank ℝ E) (m : J*M = M*J) :
    ∃ u : ℂ, ‖scaleMatrix J u‖ ≤ ‖M‖ ∧
      SliceNorm (forbidden J K Q)ᗮ (M-scaleMatrix J u) (13*w) := by
  obtain ⟨A,⟨a,b,c,d,eq⟩,n,u⟩ := f.scalar s p dim
  refine ⟨⟨a,b⟩,?_⟩
  rcases s with ⟨rfl,rfl⟩|s
  · have e : A = scaleMatrix (0:E →L[ℝ] E) ⟨a,b⟩ := by simp [eq,scaleMatrix]
    exact e ▸ And.intro n u
  have sc : ScalarList J K := .inr s
  have j : Imaginary J := s.elim And.left And.left
  have l : (1/2:ℝ) • plusConj J A = scaleMatrix J ⟨a,b⟩ := by
    rw [eq,averaged_scale j (scalar_cases sc).2.2]
  rw [← l]
  refine ⟨(averaged_norm j A).trans n,?_⟩
  have st : ∀ x ∈ (forbidden J K Q)ᗮ, J x ∈ (forbidden J K Q)ᗮ :=
    fun _ hx => (fieldLine_le.mp (field_free_full sc hx)).2.1
  have g := averaged_slice j st u (by positivity)
  have e : (1/2:ℝ) • plusConj J (M-A) = M - (1/2:ℝ) • plusConj J A := by
    have b : plusConj J (M-A) = plusConj J M - plusConj J A := by
      rw [plusConj,plusConj,plusConj,mul_sub,sub_mul]; abel
    rw [b,plus_fixed j m]
    module
  rwa [e] at g

variable {u v : ℂ}

omit [FiniteDimensional ℝ E] in
theorem scale_comm (m : J*M = M*J) (u : ℂ) :
    scaleMatrix J u * M = M * scaleMatrix J u := by
  simp only [scaleMatrix,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,m]

omit [FiniteDimensional ℝ E] in
theorem scale_j (J : E →L[ℝ] E) (v : ℂ) :
    J * scaleMatrix J v = scaleMatrix J v * J := (scale_comm rfl v).symm

omit [FiniteDimensional ℝ E] in
theorem scale_in_line (J K : E →L[ℝ] E) (u : ℂ) (x : E) :
    scaleMatrix J u x ∈ fieldLine J K x := by
  apply LineScalar.mem
  exact ⟨u.re,u.im,0,0,by simp [scaleMatrix]⟩

theorem scale_stable (s : ScalarList J K) (Q : Submodule ℝ E) (u : ℂ) :
    ∀ x ∈ (forbidden J K Q)ᗮ, scaleMatrix J u x ∈ (forbidden J K Q)ᗮ :=
  fun x a => field_free_full s a (scale_in_line J K u x)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The discrepancy between a rotation and a commuting scalar is normal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

variable {u v : ℂ}

theorem offset_normal (Y : Rot E) :
    adjoint (offset Y)*offset Y = offset Y*adjoint (offset Y) := by
  rw [offset,map_sub,adjoint_one,reverse_adj,sub_mul,sub_mul,mul_sub,
    mul_sub (op Y),one_mul,one_mul,mul_one,mul_one,← map_mul,← map_mul,
    inv_mul_cancel,mul_inv_cancel,map_one]
  abel

omit [FiniteDimensional ℝ E] in
theorem offset_comm (c : Commute J (op Y)) : J*offset Y = offset Y*J := by
  rw [offset,mul_sub,sub_mul,c.eq,mul_one,one_mul]

theorem offset_adjoint (Y : Rot E) : adjoint (offset Y) = offset Y⁻¹ := by
  rw [offset,offset,map_sub,adjoint_one,reverse_adj]

theorem scalar_normal (s : ScalarList J K) (c : Commute J (op Y)) (u : ℂ) :
    adjoint (offset Y-scaleMatrix J u)*(offset Y-scaleMatrix J u) =
      (offset Y-scaleMatrix J u)*adjoint (offset Y-scaleMatrix J u) := by
  have a : J*adjoint (offset Y) = adjoint (offset Y)*J := by
    rw [offset_adjoint]
    exact offset_comm (Spectrum.comm_inv c)
  rw [map_sub,sub_mul,sub_mul,mul_sub,mul_sub (scaleMatrix J u),
    mul_sub (offset Y),mul_sub (adjoint (scaleMatrix J u)),offset_normal,
    scale_adj (field_skew s).1,scale_comm (offset_comm c),scale_comm a,
    scale_comm (scale_j J u)]
  abel

structure SliceFit (P : Submodule ℝ E) (J : E →L[ℝ] E) (Y : Rot E)
    (u : ℂ) (h w : ℝ) : Prop where
  centre : Commute J (op Y)
  bound : ‖offset Y‖ ≤ h
  norm : ‖scaleMatrix J u‖ ≤ h
  action : SliceNorm P (offset Y-scaleMatrix J u) w

theorem GoodColumns.fit_rotation (g : GoodColumns J K Q (offset Y) w) (s : ScalarList J K)
    (p : 0 ≤ w) (dim : 4*finrank ℝ Q+8 < finrank ℝ E) (n : ‖offset Y‖ ≤ h)
    (c : Commute J (op Y)) :
    ∃ u : ℂ, SliceFit (forbidden J K Q)ᗮ J Y u h (13*w) := by
  obtain ⟨u,k,e⟩ := g.complex_fit s p dim (offset_comm c)
  exact ⟨u,c,n,k.trans n,e⟩

theorem SliceFit.inverse (s : ScalarList J K) (f : SliceFit P J Y u h w) :
    SliceFit P J Y⁻¹ (conj u) h w := by
  have n := f.action.flip (scalar_normal s f.centre u)
  rw [map_sub,offset_adjoint,scale_adj (field_skew s).1] at n
  refine ⟨Spectrum.comm_inv f.centre,(shift_inverse _).le.trans f.bound,?_,n⟩
  rw [← scale_adj (field_skew s).1,adjoint.norm_map]
  exact f.norm

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A product costs only the two restricted norms on its compressed corner. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

def innerCorner (P : Submodule ℝ E) (M : E →L[ℝ] E) :=
  P.starProjection*M*P.starProjection

theorem innerCorner_sub (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    innerCorner P (A-B) = innerCorner P A - innerCorner P B := by
  rw [innerCorner,innerCorner,innerCorner,mul_sub,sub_mul]

theorem innerCorner_add (P : Submodule ℝ E) (A B : E →L[ℝ] E) :
    innerCorner P (A+B) = innerCorner P A + innerCorner P B := by
  rw [innerCorner,innerCorner,innerCorner,mul_add,add_mul]

theorem innerCorner_norm (P : Submodule ℝ E) (A : E →L[ℝ] E) : ‖innerCorner P A‖ ≤ ‖A‖ := by
  unfold innerCorner
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) P.starProjection_norm_le).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le)))

theorem SliceNorm.restrict (a : SliceNorm P A w) (p : 0 ≤ w) : ‖A*P.starProjection‖ ≤ w := by
  refine opNorm_le_bound _ p fun x => ?_
  exact (a _ (P.starProjection_apply_mem x)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le _) p)

theorem SliceNorm.cross (a : SliceNorm P (adjoint A) r) (b : SliceNorm P B w)
    (p : 0 ≤ r) (q : 0 ≤ w) : ‖innerCorner P (A*B)‖ ≤ r*w := by
  have z : ‖P.starProjection*A‖ ≤ r := by
    rw [← adjoint.norm_map (P.starProjection*A),transpose_mul]
    have e : adjoint P.starProjection = P.starProjection := by
      ext x
      apply ext_inner_right ℝ
      intro y
      rw [adjoint_inner_left,inner_starProjection_left_eq_right]
    rw [e]
    exact a.restrict p
  rw [innerCorner,← mul_assoc,mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul z (b.restrict q) (norm_nonneg _) p)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Forgetting one block costs at most two rectangles of dimensions corank by ambient dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

def sideMap (R : Submodule ℝ E) :
    ((E →L[ℝ] R) × (R →L[ℝ] E)) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun f := R.subtypeL.comp f.1 + f.2.comp R.orthogonalProjectionOnto
  map_add' f g := by ext x; simp [add_add_add_comm]
  map_smul' c f := by ext x; simp [smul_add]

theorem side_rank (R : Submodule ℝ E) :
    finrank ℝ (LinearMap.range (sideMap R)) ≤ 2*finrank ℝ R*finrank ℝ E := by
  refine (LinearMap.finrank_range_le (sideMap R)).trans_eq ?_
  rw [finrank_prod,
    ← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] R) ≃ₗ[ℝ] E →L[ℝ] R).finrank_eq,
    ← (LinearMap.toContinuousLinearMap : (R →ₗ[ℝ] E) ≃ₗ[ℝ] R →L[ℝ] E).finrank_eq,
    finrank_linearMap,finrank_linearMap]
  ring

theorem side_member (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    A-innerCorner P A ∈ LinearMap.range (sideMap Pᗮ) := by
  refine ⟨(Pᗮ.orthogonalProjectionOnto.comp A,(P.starProjection*A).comp Pᗮ.subtypeL),?_⟩
  ext x
  change Pᗮ.starProjection (A x)+P.starProjection (A (Pᗮ.starProjection x)) =
    A x-P.starProjection (A (P.starProjection x))
  rw [starProjection_orthogonal_val,starProjection_orthogonal_val,map_sub,map_sub]
  abel

variable {H : Submodule ℝ (E →L[ℝ] E)}

theorem side_restore (f : ∃ B ∈ H, ‖innerCorner P A - B‖ ≤ r) :
    ∃ B ∈ (H ⊔ LinearMap.range (sideMap Pᗮ) : Submodule ℝ (E →L[ℝ] E)), ‖A-B‖ ≤ r := by
  obtain ⟨B,b,p⟩ := f
  refine ⟨_,mem_sup.mpr ⟨_,b,_,side_member P A,rfl⟩,?_⟩
  rwa [show A-(B+(A-innerCorner P A)) = innerCorner P A-B by abel]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Multiplicative first-order approximation on a fixed subspace, with a relative quadratic error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

variable {s δ ε : ℝ}

structure SliceJet (P : Submodule ℝ E) (U : Rot E) (A : E →L[ℝ] E) (r : ℝ) : Prop where
  positive : 0 ≤ r
  length : SliceNorm P (offset U) r
  error : ‖innerCorner P (offset U) - A‖ ≤ r^2

theorem slice_one (P : Submodule ℝ E) : SliceJet P (1 : Rot E) 0 0 := by
  constructor
  · exact le_rfl
  · intro x _; simp [offset]
  simp [innerCorner,offset]

theorem slice_letter (a : SliceNorm P (offset U) r) (p : 0 ≤ r) :
    SliceJet P U (innerCorner P (offset U)) r :=
  ⟨p,a,by rw [sub_self,norm_zero]; exact sq_nonneg _⟩

theorem SliceJet.mul (u : SliceJet P U A r) (v : SliceJet P V B s) :
    SliceJet P (U*V) (A+B) (r+s) := by
  refine ⟨add_nonneg u.positive v.positive,?_,?_⟩
  · have e : offset (U*V) = op U * offset V + offset U := by
      rw [offset,offset,offset,map_mul,mul_sub,mul_one]; abel
    rw [e,add_comm r s]
    simpa only [one_mul] using (v.length.mul (norm_op U)).add u.length
  have e : offset (U*V) = offset U + offset V + offset U * offset V := by
    simp only [offset,map_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  have g := (u.length.flip (offset_normal U)).cross v.length u.positive v.positive
  rw [e,innerCorner_add,innerCorner_add]
  rw [show innerCorner P (offset U)+innerCorner P (offset V)+innerCorner P (offset U*offset V)-
      (A+B) = (innerCorner P (offset U)-A)+(innerCorner P (offset V)-B)+
      innerCorner P (offset U*offset V) by abel]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add u.error v.error)) g).trans ?_)
  linarith only [mul_nonneg u.positive v.positive]

theorem SliceJet.pow (u : SliceJet P U A r) (n : ℕ) :
    SliceJet P (U^n) ((n:ℝ) • A) (n*r) := by
  induction n with
  | zero => simpa using (slice_one P)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
    exact ih.mul u

theorem SliceJet.extend (u : SliceJet P U A r) (rs : r ≤ s) : SliceJet P U A s :=
  ⟨u.positive.trans rs,u.length.mono rs,u.error.trans (pow_le_pow_left₀ u.positive rs _)⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A new digit separates products through the compressed corner alone. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

variable {s ε δ : ℝ}

theorem SliceJet.apart (u : SliceJet P U A r) (v : SliceJet P V B r)
    (g : ε < ‖A-B‖) (room : δ + 2*r^2 ≤ ε) : δ < ‖op U-op V‖ := by
  have h : A-B = innerCorner P (op U-op V) -
      ((innerCorner P (offset U)-A)-(innerCorner P (offset V)-B)) := by
    rw [offset,offset,innerCorner_sub,innerCorner_sub,innerCorner_sub]
    abel
  rw [h] at g
  have l := g.trans_le ((norm_sub_le _ _).trans
    (add_le_add (innerCorner_norm _ _) (norm_sub_le_of_le u.error v.error)))
  linarith only [l,room]

variable [DecidableEq (Rot E)] {S : Finset (Rot E)}
  {n k m : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}
  {I : Type} {f : I → Rot E}

structure SliceTable (P : Submodule ℝ E) {I : Type} (f : I → Rot E)
    (S : Finset (Rot E)) (H : Submodule ℝ (E →L[ℝ] E)) (r δ : ℝ) : Prop where
  mem : ∀ i, f i ∈ S
  approx : ∀ i, ∃ A ∈ H, SliceJet P (f i) A r
  apart : ∀ i j, i ≠ j → δ < ‖op (f i)-op (f j)‖

omit [DecidableEq (Rot E)] in
theorem slice_digit {i : Fin m} (p : 0 ≤ r) (u : SliceNorm P (offset U) r)
    (v : SliceJet P V A s) :
    SliceJet P (U^(i:ℕ)*V) (((i:ℕ):ℝ) • innerCorner P (offset U) + A) (m*r+s) := by
  refine (((slice_letter u p).pow i).mul v).extend (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) p

theorem SliceTable.step (a : SliceTable P f (S^n) H s δ)
    (one : 1 ∈ S) (mem : U ∈ S) (p : 0 ≤ r) (u : SliceNorm P (offset U) r)
    (o : OutsideSpan H (innerCorner P (offset U)) ε)
    (room : δ+2*((m:ℝ)*r+s)^2 ≤ ε) :
    SliceTable P (fun p : Fin m × I => U^(p.1:ℕ) * f p.2)
      (S^(m+n)) (H ⊔ ℝ ∙ innerCorner P (offset U)) (m*r+s) δ := by
  constructor
  · rintro ⟨i,x⟩
    rw [pow_add]
    exact mul_mem_mul (pow_subset_pow_right one i.isLt.le (pow_mem_pow mem)) (a.mem x)
  · rintro ⟨i,x⟩
    obtain ⟨Y,hY,j⟩ := a.approx x
    exact ⟨_,Submodule.add_mem _ (Submodule.smul_mem _ (i.val:ℝ)
      (show innerCorner P (offset U) ∈ (H ⊔ ℝ ∙ innerCorner P (offset U) : Submodule ℝ (E →L[ℝ] E))
        from (show (ℝ ∙ innerCorner P (offset U) : Submodule ℝ (E →L[ℝ] E)) ≤ H ⊔ ℝ ∙ innerCorner P (offset U) from le_sup_right) (mem_span_singleton_self _)))
      ((show H ≤ H ⊔ ℝ ∙ innerCorner P (offset U) from le_sup_left) hY), slice_digit (i := i) p u j⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ ne
  by_cases e : i = j
  · subst j
    exact (a.apart x y fun h => ne (by rw [h])).trans_le (rot_shift_le _ _ _)
  obtain ⟨Y,hY,c⟩ := a.approx x
  obtain ⟨Z,hZ,b⟩ := a.approx y
  exact (slice_digit (i := i) p u c).apart (slice_digit (i := j) p u b)
    (o.digit hY hZ fun h => e (Fin.ext h)) room

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Packing forces compression into a low-dimensional real span. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

variable [DecidableEq (Rot E)] {S : Finset (Rot E)}
  {n k m : ℕ} {H : Submodule ℝ (E →L[ℝ] E)} {ε δ : ℝ}

theorem slice_digits (one : 1 ∈ S) (en : 0 ≤ ε)
    (rich : ∀ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k →
      ∃ U ∈ S, SliceNorm P (offset U) r ∧ OutsideSpan H (innerCorner P (offset U)) ε)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) (l : n ≤ k) :
    ∃ (A : Type) (_ : Fintype A) (f : A → Rot E) (H : Submodule ℝ (E →L[ℝ] E)),
      Fintype.card A = m^n ∧ finrank ℝ H ≤ n ∧ SliceTable P f (S^(n*m)) H ((n*m:ℕ)*r) δ := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,⊥,by simp,by simp,?_,?_,?_⟩
    · simp
    · intro _
      exact ⟨0,zero_mem _,by simpa using (slice_one P)⟩
    · intro _ _ ne; exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    obtain ⟨A,fa,f,H,c,h,j⟩ := ih (by omega)
    obtain ⟨U,u,b,o⟩ := rich H (by omega)
    have t : δ+2*((n.succ*m:ℕ)*r)^2 ≤ ε := by
      refine le_trans ?_ room
      gcongr
    rw [Nat.succ_mul,Nat.add_comm,Nat.cast_add,add_mul] at t
    refine ⟨Fin m × A,inferInstance,fun p => U^(p.1:ℕ)*f p.2,_,?_,o.extend en h,?_⟩
    · rw [Fintype.card_prod,c,Fintype.card_fin,pow_succ']
    · rw [Nat.succ_mul,Nat.add_comm,Nat.cast_add,add_mul]
      exact j.step one u rn b o t

theorem slice_span (one : 1 ∈ S) (dn : 0 ≤ δ)
    (cap : ∀ D ⊆ S^(k*m), (∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ‖op U - op V‖) →
      D.card < m^k)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) :
    ∃ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k ∧
      ∀ U ∈ S, SliceNorm P (offset U) r → ∃ A ∈ H, ‖innerCorner P (offset U) - A‖ ≤ ε := by
  by_contra! bad
  have en : 0 ≤ ε := le_trans (by positivity) room
  obtain ⟨A,fa,g,H,c,_,j⟩ := slice_digits (P := P) one en bad rn room le_rfl
  have co : (univ.image g).card = m^k := by
    rw [card_image_of_injOn,card_univ,c]
    intro i _ l _ e
    by_contra ne
    have p := j.apart i l ne
    rw [e,sub_self,norm_zero] at p
    exact dn.not_gt p
  refine co.not_lt (cap _ (image_subset_iff.mpr fun i _ => j.mem i) ?_)
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨l,_,rfl⟩ := mem_image.mp hy
  exact j.apart i l fun e => ne (congrArg _ e)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A packing cap suppresses paired entries despite arbitrary motion on the exceptional block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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

open TensorProduct
variable [Nontrivial E] {μ : Law E} {t k n m : ℕ} {ε δ : ℝ}
  {H : Submodule ℝ (E →L[ℝ] E)}

theorem restricted_displacement (d : MomentLaw μ t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E)
    (err : dR E^8 * (tower t 493810)⁻¹ ≤ ε^2)
    (p : 0 ≤ ε) (norm : ‖A‖ ≤ 1) (rank : 2*finrank ℝ H < n^2)
    (tube : ∀ z ∈ μ.atoms, ∃ D ∈ H, ‖act z.2⁻¹ A - D‖ ≤ ε) :
    OnPairs J K Q A (√(dR E)*(2*ε)) := by
  obtain ⟨T,w,b⟩ := span_residual tube
  intro x y a
  have l := a.small_cross units dim (by omega : 2*finrank ℝ T < n^2)
    (residual_uniform d ord err ((frame_small _).trans norm) b)
  have v : ⟪mat (frame A) x,y⟫^2 ≤ (2*ε)^2 := l.trans_eq (by ring)
  have i := le_of_sq_le_sq ((sq_abs _).le.trans v) (by positivity)
  rw [frame,map_smul,mat_vec,smul_apply,real_inner_smul_left,abs_mul,
    abs_of_pos (inv_pos.mpr (sqrt_pos_of_pos dR_pos)),inv_mul_le_iff₀ (sqrt_pos_of_pos dR_pos)] at i
  exact i

variable [DecidableEq (Rot E)] {S : Finset (Rot E)}

set_option maxHeartbeats 500000 in
theorem relative_slice_rigidity (d : MomentLaw μ t Q J K) (ord : 4 ≤ momentOrder t (finrank ℝ E))
    (units : ScalarList J K)
    (dim : 4*finrank ℝ Q + 8 + 8*n ≤ finrank ℝ E)
    (fee : 2*(k+2*finrank ℝ Pᗮ*finrank ℝ E) ≤ n^2)
    (err : dR E^8 * (tower t 493810)⁻¹ ≤ ε^2) (p : 0 ≤ ε)
    (one : 1 ∈ S) (cap : SmallPacking S k m δ) (dn : 0 ≤ δ)
    (word : ∀ z ∈ μ.atoms, z.2⁻¹ * U * z.2 ∈ S)
    (small : ∀ z ∈ μ.atoms, SliceNorm P (offset (z.2⁻¹*U*z.2)) r)
    (norm : ‖offset U‖ ≤ 1) (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) :
    OnPairs J K Q (offset U) (√(dR E)*(2*ε)) := by
  obtain ⟨H,b,h⟩ := slice_span (k := k) (m := m) (P := P) one dn cap rn room
  have f := finrank_sup_add_finrank_inf_eq H (LinearMap.range (sideMap Pᗮ))
  have e := side_rank Pᗮ
  refine restricted_displacement d ord units dim err p norm (H := H ⊔ LinearMap.range (sideMap Pᗮ))
    (by omega) ?_
  intro z hz
  rw [act_displacement,inv_inv]
  exact side_restore (H := H) (P := P) (h _ (word z hz) (small z hz))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Bilinear bounds on one corner of an operator. Right composition keeps the two errors separate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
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
end BGT.Gap.Power.Rotations.TightEnd
end
