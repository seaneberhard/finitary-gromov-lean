/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EigenCluster

/-! A flat orbit differs from a scalar by a short rectangular product and a tiny operator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

open Submodule
variable [Nontrivial E] {r : ℕ} {η : ℝ}

theorem flat_singular (s : ScalarList J K) (p : FlatMean V J H ε u X)
    (few : 3000*(dR E*ε^2) ≤ r) (nn : 0 ≤ η) (room : 8/H ≤ η^2) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧
      ‖(op V-scaleMatrix J u)*Pᗮ.starProjection‖ ≤ η := by
  let Y := op V-scaleMatrix J u
  obtain ⟨b,a,g,l⟩ := gram_diagonal (Y := Y)
  let t := badVectors b X
  refine ⟨axis b t,?_,tail_op nn ?_⟩
  · rw [axis_rank]
    exact_mod_cast (flat_bad p b).trans few
  apply diagonal_bound b b _ (fun i => if i ∈ t then 0 else a i) _ (sq_nonneg _)
  · intro i
    split
    · exact ⟨le_rfl,sq_nonneg _⟩
    next z =>
      refine ⟨l i,(gram_cluster g i z).trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (p.gram s) (by norm_num : (0:ℝ)≤2)).trans
        ((by ring : (2:ℝ)*(4/H)=8/H).le.trans room)
  intro i
  change (adjoint Y*Y) ((axis b t)ᗮ.starProjection (b i)) = _
  rw [starProjection_orthogonal_val,axis_proj,map_sub,map_smul,g.eval]
  split <;> simp

theorem flat_factors (s : ScalarList J K) (c : Commute J (op V))
    (f : FlatPowers J V (2*H) ε) (pos : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (non : 0 ≤ η) (room : 8/H ≤ η^2) :
    ∃ (u : ℂ) (A : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (B : E →L[ℝ] EuclideanSpace ℝ (Fin r)),
      ‖u‖ = 1 ∧ ‖A‖ ≤ 2 ∧ ‖B‖ ≤ 1 ∧ ‖op V-scaleMatrix J u-A.comp B‖ ≤ η := by
  obtain ⟨u,X,g⟩ := flat_mean s c f pos nn tiny
  obtain ⟨P,h,l⟩ := flat_singular s g few non room
  obtain ⟨A,B,j,k,e⟩ := project_factors (F := EuclideanSpace ℝ (Fin r))
    (h.trans_eq finrank_euclideanSpace_fin.symm)
  let Y := op V-scaleMatrix J u
  have a : ‖Y‖ ≤ 2 := (norm_sub_le _ _).trans ((add_le_add (norm_op V)
      ((scale_bound (scalar_cases s).1 _).trans_eq g.unit)).trans_eq (by norm_num))
  refine ⟨u,Y.comp A,B,g.unit,(opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) j).trans a),k,?_⟩
  rw [comp_assoc,e]
  rw [starProjection_orthogonal,mul_sub] at l
  exact l

end Sketch
end BGT.Gap.Power.Rotations
