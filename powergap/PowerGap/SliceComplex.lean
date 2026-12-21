/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceAverage

/-! Scalar approximation by a linear combination of the identity and the first imaginary unit. -/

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
end BGT.Gap.Power.Rotations
