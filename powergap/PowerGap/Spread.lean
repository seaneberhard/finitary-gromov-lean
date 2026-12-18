/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Peel

/-! After a spectral cut on a harmonic tensor, the component in the insertion space is small and very flat. -/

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

def Spread (L : Submodule ℝ (E ⊗[ℝ] F)) (l : ℝ) :=
  ∀ H ∈ L, √(finrank ℝ E:ℝ)*‖mat H‖ ≤ l*‖H‖

theorem Spread.projection (a : Spread L l) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l) (fit : 20*l^2*√(r:ℝ) ≤ √(finrank ℝ E:ℝ))
    (h : H ∈ L) : l*‖firstOp P.starProjection H‖ ≤ ‖H‖/20 := by
  have p := zero_le_one.trans lp
  have w : √(finrank ℝ P:ℝ) ≤ √(r:ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr rank)
  refine (mul_le_mul_of_nonneg_left (first_rank _ _) p).trans ?_
  have q := a H h
  have f := (mul_le_mul_of_nonneg_right fit (norm_nonneg (mat H))).trans q
  have e := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 20*l^2)
  have v := (mul_le_mul_of_nonneg_right e (norm_nonneg (mat H))).trans f
  apply le_of_mul_le_mul_left _ (show 0 < l by linarith)
  linarith

theorem projection_pair (hz : Z ∈ Lᗮ) (P : Submodule ℝ E)
    (hw : W = firstOp Pᗮ.starProjection Z) (hh : H = L.starProjection W) :
    ‖H‖^2 = -⟪firstOp P.starProjection H,Z⟫ := by
  have h : H ∈ L := hh.symm ▸ (show L.starProjection W ∈ L from (L.orthogonalProjectionOnto W).prop)
  have v : ⟪H,W⟫ = ‖H‖^2 := by rw [hh,proj_inner]
  rw [← v,hw,first_orth,inner_sub_right,(mem_orthogonal _ _).mp hz _ h,zero_sub,first_move]

theorem Spread.return_bound (a : Spread L l) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l) (fit : 20*l^2*√(r:ℝ) ≤ √(finrank ℝ E:ℝ))
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (hh : H = L.starProjection W) :
    l * ‖H‖ ≤ 1/20 := by
  have h : H ∈ L := hh.symm ▸ (show L.starProjection W ∈ L from (L.orthogonalProjectionOnto W).prop)
  have q := a.projection rank lp fit h
  by_cases z : H = 0
  · rw [z,norm_zero,mul_zero]; norm_num
  have v : ‖H‖^2 ≤ ‖firstOp P.starProjection H‖ := by
    rw [projection_pair hz P hw hh]
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) norm)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  linarith only [q,mul_le_mul_of_nonneg_left v (zero_le_one.trans lp)]

theorem Spread.return_flat (a : Spread L l) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l) (fit : 20*l^2*√(r:ℝ) ≤ √(finrank ℝ E:ℝ))
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2) :
    ‖L.starProjection W‖ ≤ 1/20 ∧
      √(finrank ℝ E:ℝ)*‖mat (Lᗮ.starProjection W)‖ ≤ 8/5 := by
  have k := a.return_bound rank lp fit hz norm hw rfl
  refine ⟨(le_mul_of_one_le_left (norm_nonneg _) lp).trans k,?_⟩
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  have v := (a (L.starProjection W) (L.orthogonalProjectionOnto W).prop).trans k
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add flat v).trans (by norm_num)

set_option exponentiation.threshold 1200000

theorem spread_fit {t n : ℕ} (big : 600001 ≤ t) (dim : t^280498 ≤ n) :
    20*(power t 29670)^2*√(↑(t^121800:ℕ):ℝ) ≤ √(n:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,← pow_mul]
  have eq : (power t 29670)^4 = power t 118680 := by simp only [power,← Nat.cast_pow,← pow_mul]
  rw [eq,mul_assoc]
  change 20^2*(power t 118680 * power t 121800) ≤ _
  rw [power_mul]
  exact (power_gain big (by decide : 118680+121800 < 280498) (by norm_num)).trans
    (Nat.cast_le.mpr dim)

end Sketch
end BGT.Gap.Power.Rotations
