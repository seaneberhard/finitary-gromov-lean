/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SingularCut

/-! Pad the leading singular subspace to a common dimension. A pair of rectangular contraction balls then parametrizes all the retained operators. -/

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
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {r : ℕ}

theorem embed_axes (le : finrank ℝ E ≤ finrank ℝ F) : Nonempty (E →ₗᵢ[ℝ] F) := by
  let a := (univ : Finset (Fin (finrank ℝ E))).map (Fin.castLEEmb le)
  let Q := axis (stdOrthonormalBasis ℝ F) a
  have m : finrank ℝ Q = finrank ℝ E := by
    unfold Q a
    rw [axis_rank,card_map,card_univ,Fintype.card_fin]
  let g := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ Q) (finCongr m.symm)
  exact ⟨Q.subtypeₗᵢ.comp g.toLinearIsometry⟩

theorem project_factors (le : finrank ℝ P ≤ finrank ℝ F) :
    ∃ (A : F →L[ℝ] E) (B : E →L[ℝ] F), ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ A.comp B = P.starProjection := by
  obtain ⟨u⟩ := embed_axes le
  have h := u.norm_toContinuousLinearMap_le
  refine ⟨P.subtypeL.comp (adjoint u.toContinuousLinearMap),
    u.toContinuousLinearMap.comp P.orthogonalProjectionOnto,?_,?_,?_⟩
  · refine (opNorm_comp_le _ _).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) P.subtypeₗᵢ.norm_toContinuousLinearMap_le).trans h
  · exact (opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h).trans P.orthogonalProjectionOnto_norm_le)
  rw [comp_assoc,← comp_assoc (adjoint u.toContinuousLinearMap),u.adjoint_comp_self]
  rfl

theorem singular_factors (p : 0 < ε) (b : ‖X‖ ≤ 2)
    (a : realTr (adjoint X*X) ≤ (r:ℝ)*ε^2) :
    ∃ (A : EuclideanSpace ℝ (Fin r) →L[ℝ] E) (B : E →L[ℝ] EuclideanSpace ℝ (Fin r)),
      ‖A‖ ≤ 2 ∧ ‖B‖ ≤ 1 ∧ ‖X-A.comp B‖ ≤ ε := by
  obtain ⟨P,m,c⟩ := small_singular p a
  obtain ⟨A,B,f,g,e⟩ := project_factors (F := EuclideanSpace ℝ (Fin r))
    (m.trans_eq finrank_euclideanSpace_fin.symm)
  refine ⟨X.comp A,B,(opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) f).trans b),g,?_⟩
  rw [comp_assoc,e]
  change ‖X-X*P.starProjection‖ ≤ ε
  rw [Submodule.starProjection_orthogonal,mul_sub] at c
  exact c

end Sketch
end BGT.Gap.Power.Rotations
