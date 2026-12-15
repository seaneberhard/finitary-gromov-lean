import Vtlean.NonVN.FiniteEnergy

/-!
# Diagonalizing finite energy in its finite-dimensional support
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open scoped RealInnerProductSpace
open Marking
variable {S : Finset G} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace FiniteEnergy
omit [Group G]

private theorem symmetric_diagonal [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    ∃ (n : ℕ) (e : Fin n → E), Orthonormal ℝ e ∧
      ∀ z, ⟪z,T z⟫ = ∑ i, ⟪e i,T (e i)⟫*⟪e i,z⟫^2 := by
  let e := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  have he (i) : T (e i) = μ i • (e i) := by
    simp [e,μ,hT.apply_eigenvectorBasis]
  refine ⟨_,e,e.orthonormal,?_⟩
  intro z
  conv_lhs =>
    arg 3
    rw [←e.sum_repr z]
  rw [map_sum,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.repr_apply_apply,map_smul,he,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    e.orthonormal.1,real_inner_comm z (e i)]
  ring

private theorem diagonal_atoms {ι : Type u} (I : Finset ι) (w : ι → ℝ) (v : ι → E)
    [FiniteDimensional ℝ E] :
    ∃ (n : ℕ) (e : Fin n → E), Orthonormal ℝ e ∧
      ∀ z, (∑ i ∈ I, w i*⟪v i,z⟫^2) =
        ∑ j, (∑ i ∈ I, w i*⟪v i,e j⟫^2)*⟪e j,z⟫^2 := by
  let T : E →ₗ[ℝ] E := ∑ i ∈ I, w i • ((innerₗ E) (v i)).smulRight (v i)
  have ht (x y : E) : ⟪x,T y⟫ = ∑ i ∈ I, w i*⟪v i,x⟫*⟪v i,y⟫ := by
    simp only [T,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
      innerₗ_apply_apply,inner_sum,real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm x (v i)]
    ring
  have hs : T.IsSymmetric := by
    intro x y
    rw [real_inner_comm,ht,ht]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  obtain ⟨n,e,he,h⟩ := symmetric_diagonal T hs
  refine ⟨n,e,he,?_⟩
  intro z
  simpa only [ht,pow_two,mul_assoc] using h z

theorem diagonal {q : E → ℝ} (h : FiniteEnergy q) :
    ∃ (n : ℕ) (e : Fin n → E), Orthonormal ℝ e ∧
      ∀ z, q z = ∑ i, q (e i)*⟪e i,z⟫^2 := by
  classical
  obtain ⟨ι,I,w,v,_,_,hq⟩ := h
  let W := Submodule.span ℝ (v '' (I:Set ι))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (I.finite_toSet.image v)
  have hv (i) (hi : i ∈ I) : v i ∈ W :=
    Submodule.subset_span ⟨i,hi,rfl⟩
  let u : ι → W := fun i => if hi : i ∈ I then ⟨v i,hv i hi⟩ else 0
  have hu (i) (hi : i ∈ I) : ↑(u i) = v i := by simp [u,hi]
  have hproj (z : E) : q z = ∑ i ∈ I, w i*⟪u i,W.orthogonalProjectionOnto z⟫^2 := by
    rw [hq]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,hu i hi,real_inner_comm]
  obtain ⟨n,e,he,hd⟩ := diagonal_atoms I w u
  refine ⟨n,_,he.comp_linearIsometry W.subtypeₗᵢ,?_⟩
  intro z
  rw [hproj,hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = q (↑(e i):E)*⟪(↑(e i):E),z⟫^2
  rw [hproj,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

end FiniteEnergy

end Vtlean.NonVN
