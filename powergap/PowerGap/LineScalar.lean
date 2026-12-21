/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FineColumns
public import PowerGap.ScalarNorm

/-! Maps from the real span of the scalar units are determined isometrically on one unit vector. -/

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

def LineScalar (J K M : E →L[ℝ] E) : Prop :=
  ∃ a b c d : ℝ, M = (a • (1:E →L[ℝ] E) + b • J) + c • K + d • (J*K)

omit [FiniteDimensional ℝ E] in
theorem line_scalar (s : y ∈ fieldLine J K x) :
    ∃ M, LineScalar J K M ∧ M x = y := by
  obtain ⟨u,i,v,j,rfl⟩ := mem_sup.mp s
  obtain ⟨p,l,q,f,rfl⟩ := mem_sup.mp i
  obtain ⟨m,t,n,g,rfl⟩ := mem_sup.mp j
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp l
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp f
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp t
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp g
  refine ⟨_,⟨a,b,c,d,rfl⟩,?_⟩
  simp only [add_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,add_assoc]

omit [FiniteDimensional ℝ E] in
theorem LineScalar.mem (s : LineScalar J K M) (x : E) : M x ∈ fieldLine J K x := by
  obtain ⟨a,b,c,d,rfl⟩ := s
  let L := fieldLine J K x
  obtain ⟨p,q,r,t⟩ := (fieldLine_le (P := L) (J := J) (K := K) (x := x)).mp le_rfl
  exact L.add_mem (L.add_mem (L.add_mem (L.smul_mem a p) (L.smul_mem b q))
    (L.smul_mem c r)) (L.smul_mem d t)

omit [FiniteDimensional ℝ E] in
theorem LineScalar.sub (s : LineScalar J K A) (t : LineScalar J K B) :
    LineScalar J K (A-B) := by
  obtain ⟨a,b,c,d,rfl⟩ := s
  obtain ⟨e,f,g,h,rfl⟩ := t
  refine ⟨a-e,b-f,c-g,d-h,?_⟩
  simp only [sub_smul]
  abel

theorem LineScalar.norm_at (s : ScalarList J K) (t : LineScalar J K M) (u : ‖x‖ = 1) :
    ‖M‖ ≤ ‖M x‖ := by
  have r : Scaled M := by
    obtain ⟨a,b,c,d,rfl⟩ := t
    exact s.scaled a b c d
  obtain ⟨a,p,e⟩ := r
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_gram,e,norm_smul,Real.norm_of_nonneg p,
    ← real_inner_self_eq_norm_sq,← M.adjoint_inner_left,← mul_apply_eq_comp,
    e,smul_apply,one_apply_eq_self,real_inner_smul_left,real_inner_self_eq_norm_sq,
    u,one_pow,mul_one]
  exact mul_le_of_le_one_right p (opNorm_le_bound _ zero_le_one fun v => by simp)

end Sketch
end BGT.Gap.Power.Rotations
