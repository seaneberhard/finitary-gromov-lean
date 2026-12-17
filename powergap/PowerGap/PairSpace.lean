/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairAssembly

/-! The insertion space is stable under all rotations that commute with the scalar list. Its orthogonal complement passes every first-slot harmonic test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

omit [FiniteDimensional ℝ F] in
theorem insert_mem (j : I) (u : UnitIndex J K) (W : Tail j D) :
    insertPair b c j (unitTensor J K u) W ∈ inserts b c J K := by
  let p : I × UnitIndex J K := (j,u)
  let Y : Pieces I D J K := Pi.single p W
  refine ⟨Y,?_⟩
  change (∑ q, insertPair b c q.1 (unitTensor J K q.2) (Y q)) = _
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · rw [show Y p = W from Pi.single_eq_same _ _]
  intro q _ e
  rw [show Y q = 0 from Pi.single_eq_of_ne e _,map_zero]

theorem inserts_orth {T : E ⊗[ℝ] F} (h : T ∈ (inserts b c J K)ᗮ) :
    FirstHarmonic b c J K T := by
  intro j y
  apply unit_span
  intro u
  rw [← insert_test]
  exact (Submodule.mem_orthogonal _ _).mp h _ (insert_mem _ _ _ _ _)

variable [DecidableEq D]

def rotatedParts (V : Rot E) (X : Pieces I D J K) : Pieces I D J K :=
  fun p => liftRot b (tails p.1 D) V (X p)

theorem assembly_rotate (j : J*op V = op V*J) (k : K*op V = op V*K) (X : Pieces I D J K) :
    rotateFirst b c V (assemble b c J K X) = assemble b c J K (rotatedParts b V X) := by
  change rotateFirst b c V (∑ p, insertPair b c p.1 (unitTensor J K p.2) (X p)) =
    ∑ p, insertPair b c p.1 (unitTensor J K p.2) (rotatedParts b V X p)
  rw [map_sum]
  exact sum_congr rfl fun p _ => by rw [insert_rotate,unit_fixed j k]; rfl

theorem inserts_project (j : J*op V = op V*J) (k : K*op V = op V*K) (T : E ⊗[ℝ] F) :
    (inserts b c J K).starProjection (rotateFirst b c V T) =
      rotateFirst b c V ((inserts b c J K).starProjection T) := by
  let L := inserts b c J K
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change rotateFirst b c V (L.starProjection T) ∈ L
    have m : L.starProjection T ∈ L := (L.orthogonalProjectionOnto T).prop
    obtain ⟨X,e⟩ := m
    exact ⟨rotatedParts b V X,by rw [← e,assembly_rotate b c j k]⟩
  rintro _ ⟨X,rfl⟩
  let Y : Pieces I D J K := fun p => (liftRot b (tails p.1 D) V).symm (X p)
  have e : rotateFirst b c V (assemble b c J K Y) = assemble b c J K X := by
    rw [assembly_rotate b c j k]
    exact congrArg _ (funext fun p => LinearIsometryEquiv.apply_symm_apply _ _)
  rw [← e,← map_sub,LinearIsometryEquiv.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero _ _ (show assemble b c J K Y ∈ L from ⟨Y,rfl⟩)

theorem inserts_stable {A : Type} [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}
    (j : Central s U J) (k : Central s U K) :
    BlockStable b c s U (inserts b c J K) :=
  fun _ h _ => inserts_project b c (central_rel j h) (central_rel k h) _

end Sketch
end BGT.Gap.Power.Rotations
