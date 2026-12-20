/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianPolar

/-! Commutators on a child grow by at most six times the squared off-diagonal bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

theorem SmallCross.corner_product {Y Z : Rot P} (h : SmallCross P U τ) (k : SmallCross P V τ)
    (p : 0 ≤ τ) (a : ‖op Y-cornerMap P P U‖ ≤ τ^2)
    (b : ‖op Z-cornerMap P P V‖ ≤ τ^2) :
    ‖op Y*op Z-cornerMap P P (U*V)‖ ≤ 3*τ^2 := by
  let X := cornerMap P P U
  let W := cornerMap P P V
  have d : ‖op Y*op Z-X*W‖ ≤ τ^2+τ^2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X*op Z) _).trans ?_
    rw [← sub_mul,← mul_sub,op_right]
    exact add_le_add a ((norm_mul_le X (op Z-W)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (corner_bound _ _ _)).trans b))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X*W) _).trans ?_
  have v : ‖X*W-cornerMap P P (U*V)‖ ≤ τ^2 := by erw [norm_sub_rev (X*W) (cornerMap P P (U*V))]; exact h.corner_mul k p
  linarith only [d,v]

theorem corner_dist (P : Submodule ℝ E) (U V : Rot E) :
    ‖cornerMap P P U-cornerMap P P V‖ ≤ ‖op U-op V‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) ?_
  intro v
  change ‖P.orthogonalProjectionOnto (U v)-P.orthogonalProjectionOnto (V v)‖ ≤ _
  rw [← map_sub]
  exact (P.orthogonalProjectionOnto.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) P.orthogonalProjectionOnto_norm_le).trans
      ((op U-op V).le_opNorm v))

theorem SmallCross.corner_comm {Y Z : Rot P} (h : SmallCross P U τ) (k : SmallCross P V τ)
    (p : 0 ≤ τ) (a : ‖op Y-cornerMap P P U‖ ≤ τ^2)
    (b : ‖op Z-cornerMap P P V‖ ≤ τ^2) (near : ‖op U*op V-op V*op U‖ ≤ ε) :
    ‖op Y*op Z-op Z*op Y‖ ≤ ε+6*τ^2 := by
  have e := corner_dist P (U*V) (V*U)
  rw [map_mul,map_mul] at e
  refine (three_distances _ _ (cornerMap P P (U*V)) (cornerMap P P (V*U))).trans ?_
  linarith only [h.corner_product k p a b,k.corner_product h p b a,e.trans near]

end Sketch
end BGT.Gap.Power.Rotations
