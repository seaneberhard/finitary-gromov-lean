/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Spread

/-! Control both the operator norm and the restriction to a low-dimensional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {D : E →L[ℝ] E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

def StableSpread (L : Submodule ℝ (E ⊗[ℝ] F)) (l : ℝ) (r : ℕ) :=
  Spread L l ∧ ∀ P : Submodule ℝ E, finrank ℝ P ≤ r →
    ∀ H ∈ L, l*‖firstOp P.starProjection H‖ ≤ ‖H‖/20

theorem StableSpread.return_bound (a : StableSpread L l r) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l)
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (hh : H = L.starProjection W) :
    l * ‖H‖ ≤ 1/20 := by
  have h : H ∈ L := hh.symm ▸ (show L.starProjection W ∈ L from (L.orthogonalProjectionOnto W).prop)
  have q := a.2 P rank H h
  by_cases z : H = 0
  · rw [z,norm_zero,mul_zero]; norm_num
  have v : ‖H‖^2 ≤ ‖firstOp P.starProjection H‖ := by
    rw [projection_pair hz P hw hh]
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) norm)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  linarith only [q,mul_le_mul_of_nonneg_left v (zero_le_one.trans lp)]

theorem StableSpread.return_flat (a : StableSpread L l r) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l)
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2) :
    ‖L.starProjection W‖ ≤ 1/20 ∧
      √(finrank ℝ E:ℝ)*‖mat (Lᗮ.starProjection W)‖ ≤ 8/5 := by
  have k := a.return_bound rank lp hz norm hw rfl
  refine ⟨(le_mul_of_one_le_left (norm_nonneg _) lp).trans k,?_⟩
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  have v := (a.1 (L.starProjection W) (L.orthogonalProjectionOnto W).prop).trans k
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add flat v).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
