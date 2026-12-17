/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.UtilityOrder
public import Mathlib.Topology.MetricSpace.Contracting

/-! A Lipschitz operator with nonpositive monotonicity pairing has a unique fixed point. A damped iteration is a strict contraction in the Hilbert norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {T : F → F} {a K L : ℝ}

theorem damped_step (x y : F) (d : ⟪y,x⟫ ≤ 0) (l : ‖y‖ ≤ K*‖x‖)
    (p : 0 < a) (s : a ≤ 1) (w : a*(1+K^2) ≤ 1) :
    ‖(1-a) • x+a • y‖ ≤ (1-a/2)*‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (norm_nonneg _))
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr s),
    Real.norm_of_nonneg p.le,real_inner_smul_left,real_inner_smul_right,real_inner_comm y x]
  have g := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s)
    (mul_nonpos_of_nonneg_of_nonpos p.le d)
  have h := pow_le_pow_left₀ (mul_nonneg p.le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left l p.le) 2
  have z := mul_le_mul_of_nonneg_right w (mul_nonneg p.le (sq_nonneg ‖x‖))
  linarith only [g,h,z,sq_nonneg (a*‖x‖)]

theorem damped [CompleteSpace F] (l : ∀ x y, ‖T x-T y‖ ≤ K*‖x-y‖)
    (d : ∀ x y, ⟪T x-T y,x-y⟫ ≤ 0) : ∃ x, T x = x := by
  let a := (1+K^2)⁻¹
  have p : 0 < a := by unfold a; positivity
  have s : a ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg K))
  have w : a*(1+K^2) ≤ 1 := (inv_mul_cancel₀ (by positivity : 1+K^2 ≠ 0)).le
  let R := fun x => (1-a) • x+a • T x
  let C : NNReal := ⟨1-a/2,by linarith⟩
  have h : ContractingWith C R := by
    refine ⟨NNReal.coe_lt_coe.mp (show 1-a/2 < (1:ℝ) by linarith),?_⟩
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have v := damped_step _ _ (d x y) (l x y) p s w
    unfold R
    rw [add_sub_add_comm,← smul_sub,← smul_sub]
    exact v
  let x := h.fixedPoint R
  have e : (1-a) • x+a • T x = x := h.fixedPoint_isFixedPt
  rw [sub_smul,one_smul,sub_add_eq_add_sub,sub_eq_iff_eq_add] at e
  exact ⟨x,(smul_right_injective F p.ne') (add_left_cancel e)⟩

theorem damped_residual (d : ∀ x y, ⟪T x-T y,x-y⟫ ≤ 0) {x y : F} (fix : T x = x) :
    ‖x-y‖ ≤ ‖T y-y‖ := by
  by_cases e : x-y = 0
  · rw [e,norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr e)
  have h := d x y
  rw [fix] at h
  rw [← sq,← real_inner_self_eq_norm_sq]
  refine le_trans ?_ (real_inner_le_norm (T y-y) (x-y))
  rw [inner_sub_left] at h ⊢
  rw [inner_sub_left]
  linarith only [h]

end Sketch
end BGT.Gap.Power.Rotations
