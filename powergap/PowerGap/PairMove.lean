/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotProjection

/-! A rotation fixing the exceptional space can only move the surviving component through the motion of its lower order pieces. -/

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

variable (Q : Submodule ℝ E)

theorem fixed_proj (v : ∀ x ∈ Q, V x = x) :
    Q.starProjection * op V = op V * Q.starProjection := by
  ext x
  change Q.starProjection (V x) = V (Q.starProjection x)
  rw [v _ (show Q.starProjection x ∈ Q from (Q.orthogonalProjectionOnto x).prop)]
  apply eq_starProjection_of_mem_of_inner_eq_zero (Q.orthogonalProjectionOnto x).prop
  intro y hy
  rw [inner_sub_left]
  have k := V.inner_map_map x y
  rw [v y hy] at k
  rw [k,← inner_sub_left]
  exact starProjection_inner_eq_zero _ _ hy

theorem fixed_complement (v : ∀ x ∈ Q, V x = x) (W : Rot F) (T : E ⊗[ℝ] F) :
    firstOp Qᗮ.starProjection (congrIsometry V W T) =
      congrIsometry V W (firstOp Qᗮ.starProjection T) := by
  apply sub_eq_zero.mp
  rw [first_interchange,opposite,fixed_proj Q v,sub_self]
  apply mat_injective
  ext y
  rw [first_apply,map_zero]
  rfl

variable [DecidableEq D]

theorem assembly_motion (j : J*op V = op V*J) (k : K*op V = op V*K)
    (X : Pieces I D J K) {r : ℝ}
    (h : ∀ q, ‖X q - liftRot b (tails q.1 D) V (X q)‖ ≤ r) :
    ‖assemble b c J K X - rotateFirst b c V (assemble b c J K X)‖ ≤
        (Fintype.card (I × UnitIndex J K):ℝ)*r := by
  rw [assembly_rotate b c j k,← map_sub]
  change ‖∑ q, insertPair b c q.1 (unitTensor J K q.2) ((X-rotatedParts b V X) q)‖ ≤ _
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun q _ => by rw [insert_norm,unit_norm,mul_one]; exact h q

theorem part_motion (v : ∀ x ∈ Q, V x = x) {T H : E ⊗[ℝ] F} {δ r : ℝ}
    (e : ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ δ)
    (h : ‖H-rotateFirst b c V H‖ ≤ r) :
    ‖firstOp Qᗮ.starProjection (T-rotateFirst b c V T)‖ ≤ 2*δ+r := by
  let g := rotateFirst b c V
  have eq : T-g T = (T-H)-g (T-H) + (H-g H) := by rw [map_sub]; abel
  change ‖firstOp Qᗮ.starProjection (T-g T)‖ ≤ _
  rw [eq,first_sum,first_sub]
  have k : firstOp Qᗮ.starProjection (g (T-H)) = g (firstOp Qᗮ.starProjection (T-H)) :=
    fixed_complement Q v _ _
  rw [k,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    ((first_contract _ _).trans h))
  rw [g.norm_map]
  exact add_le_add e e

end Sketch
end BGT.Gap.Power.Rotations
