/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RectangularFactors

/-! A diameter cover of a family of near-low-rank maps using one common pair of rectangular spaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {r : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem rectangle_distance {A C : F →L[ℝ] E} {B D : E →L[ℝ] F}
    (a : ‖A‖ ≤ 2) (d : ‖D‖ ≤ 1) (u : ‖B-D‖ ≤ ε) (v : ‖A-C‖ ≤ ε) :
    ‖A.comp B - C.comp D‖ ≤ 3*ε := by
  rw [← sub_add_sub_cancel _ (A.comp D),← comp_sub,← sub_comp]
  refine (norm_add_le _ _).trans ?_
  have h := (opNorm_comp_le A (B-D)).trans
    (mul_le_mul a u (norm_nonneg _) (by norm_num))
  have g := (opNorm_comp_le (A-C) D).trans
    ((mul_le_of_le_one_right (norm_nonneg _) d).trans v)
  exact (add_le_add h g).trans_eq (by ring)

omit [FiniteDimensional ℝ E] in
theorem dist_through (X Y M N : E →L[ℝ] E) :
    ‖X-Y‖ ≤ ‖X-M‖ + ‖M-N‖ + ‖Y-N‖ := by
  simp only [← dist_eq_norm]
  exact (dist_triangle X N Y).trans
    (add_le_add (dist_triangle X M N) (dist_comm N Y).le)

variable {I : Type} [Finite I] {u : Finset I} {T : I → E →L[ℝ] E}

theorem rectangle_cost (u : Finset I) (V : I → F →L[ℝ] E)
    (v : ∀ i ∈ u, ‖V i‖ ≤ 2) :
    cost u V (1/100000) ≤ 2^(20*(finrank ℝ F * finrank ℝ E)) := by
  have l := volume_cost u V (by norm_num : (0:ℝ) < 1/400000)
    (by norm_num : (1/400000+1/400000)+(1/400000+1/400000) ≤ (1:ℝ)/100000)
    (by norm_num : (2:ℝ)+1/400000 ≤ 2^20*(1/400000)) v
  rwa [← (LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] E) ≃ₗ[ℝ] F →L[ℝ] E).finrank_eq,
    Module.finrank_linearMap] at l

theorem factor_cost (b : ∀ i ∈ u, ‖T i‖ ≤ 2)
    (a : ∀ i ∈ u, realTr (adjoint (T i)*T i) ≤ (r:ℝ)*(1/100000)^2) :
    cost u T (1/10000) ≤ 2^(40*(r * finrank ℝ E)) := by
  classical
  let F := EuclideanSpace ℝ (Fin r)
  have ex (i : I) : ∃ (X : F →L[ℝ] E) (Y : E →L[ℝ] F),
      ‖X‖ ≤ 2 ∧ ‖Y‖ ≤ 1 ∧ (i ∈ u → ‖T i-X.comp Y‖ ≤ 1/100000) := by
    by_cases h : i ∈ u
    · obtain ⟨X,Y,x,y,e⟩ := singular_factors (by norm_num) (b i h) (a i h)
      exact ⟨X,Y,x,y,fun _ => e⟩
    exact ⟨0,0,by simp,by simp,fun l => (h l).elim⟩
  choose X Y h using ex
  have v := rectangle_cost u X (fun i _ => (h i).1)
  have w := rectangle_cost u Y (fun i _ => (h i).2.1.trans (by norm_num))
  refine (joint_cost u T X Y (σ := 1/100000) ?_).trans
    ((Nat.mul_le_mul v w).trans_eq ?_)
  swap
  · unfold F
    rw [finrank_euclideanSpace_fin,Nat.mul_comm _ r,← pow_add]
    congr 1
    ring
  intro i hi j hj c d
  have m := rectangle_distance (h i).1 (h j).2.1 d c
  exact (dist_through _ _ _ _).trans ((add_le_add (add_le_add
    ((h i).2.2 hi) m) ((h j).2.2 hj)).trans (by norm_num))

end Sketch
end BGT.Gap.Power.Rotations
