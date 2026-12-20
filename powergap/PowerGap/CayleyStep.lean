/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DesignBlock

/-! First-order rotations obtained by the Cayley transform of a skew contraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 25000000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

open ContinuousLinearMap
variable [FiniteDimensional ℝ E] {H D : E →L[ℝ] E} {s : ℝ}

structure Tangent (Q : Submodule ℝ E) (J K H : E →L[ℝ] E) : Prop where
  skew : adjoint H = -H
  bound : ‖H‖ ≤ 1
  left : J * H = H * J
  right : K * H = H * K
  kill : ∀ x ∈ Q, H x = 0

def shift (H : E →L[ℝ] E) (a : ℝ) := (1 : E →L[ℝ] E) + a • H

omit [FiniteDimensional ℝ E] in
theorem shift_apply (H : E →L[ℝ] E) (a : ℝ) (x : E) : shift H a x = x + a • H x := rfl

theorem Tangent.perp (h : Tangent Q J K H) (x : E) : ⟪x,H x⟫ = 0 := by
  have a := adjoint_inner_left H x x
  rw [h.skew,neg_apply,inner_neg_left,real_inner_comm] at a
  linarith

theorem Tangent.shift_norm (h : Tangent Q J K H) (a : ℝ) (x : E) :
    ‖shift H a x‖^2 = ‖x‖^2 + ‖a • H x‖^2 := by
  rw [shift_apply,norm_add_sq_real,real_inner_smul_right,h.perp]
  ring

theorem Tangent.lower (h : Tangent Q J K H) (a : ℝ) (x : E) : ‖x‖ ≤ ‖shift H a x‖ := by
  nlinarith [h.shift_norm a x,norm_nonneg (shift H a x),sq_nonneg ‖a • H x‖]

theorem Tangent.inj (h : Tangent Q J K H) (a : ℝ) : Function.Injective (shift H a) := by
  intro x y eq
  have g := h.lower a (x-y)
  rw [map_sub,eq,sub_self,norm_zero] at g
  exact sub_eq_zero.mp (norm_le_zero_iff.mp g)

def Tangent.equiv (h : Tangent Q J K H) (a : ℝ) :=
  LinearEquiv.ofInjectiveEndo (shift H a).toLinearMap (h.inj a)

def Tangent.cayley (h : Tangent Q J K H) (s : ℝ) : Rot E :=
  ⟨(h.equiv (-(s/2))).symm.trans (h.equiv (s/2)),by
    intro x
    obtain ⟨y,rfl⟩ := (h.equiv (-(s/2))).surjective x
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    change ‖shift H (s/2) y‖ = ‖shift H (-(s/2)) y‖
    have e : ‖shift H (s/2) y‖^2 = ‖shift H (-(s/2)) y‖^2 := by
      rw [h.shift_norm,h.shift_norm,neg_smul,norm_neg]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e⟩

theorem Tangent.cayley_apply (h : Tangent Q J K H) (s : ℝ) (y : E) :
    h.cayley s (shift H (-(s/2)) y) = shift H (s/2) y := by
  change h.equiv (s/2) ((h.equiv (-(s/2))).symm (h.equiv (-(s/2)) y)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem shift_comm (c : D*H = H*D) (a : ℝ) (x : E) :
    D (shift H a x) = shift H a (D x) := by
  have e : D (H x) = H (D x) := congrArg (fun T : E →L[ℝ] E => T x) c
  rw [shift_apply,map_add,map_smul,e,shift_apply]

theorem Tangent.cayley_comm (h : Tangent Q J K H) (s : ℝ) (c : D*H = H*D) :
    D * op (h.cayley s) = op (h.cayley s) * D := by
  ext x
  obtain ⟨y,hy⟩ := (h.equiv (-(s/2))).surjective x
  change shift H (-(s/2)) y = x at hy
  rw [← hy]
  change D (h.cayley s (shift H _ _)) = h.cayley s (D (shift H _ _))
  rw [h.cayley_apply,shift_comm c,shift_comm c,h.cayley_apply]

theorem Tangent.admissible (h : Tangent Q J K H) (s : ℝ) : Admissible Q J K (h.cayley s) := by
  refine ⟨h.cayley_comm s h.left,h.cayley_comm s h.right,?_⟩
  intro x hx
  simpa only [shift_apply,h.kill x hx,smul_zero,add_zero] using h.cayley_apply s x

theorem Tangent.contract (h : Tangent Q J K H) (x : E) : ‖H x‖ ≤ ‖x‖ :=
  (H.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h.bound)

theorem Tangent.remainder (h : Tangent Q J K H) (s : ℝ) :
    ‖op (h.cayley s) - 1 - s • H‖ ≤ s^2 := by
  apply opNorm_le_bound _ (sq_nonneg _)
  intro x
  obtain ⟨y,hy⟩ := (h.equiv (-(s/2))).surjective x
  change shift H (-(s/2)) y = x at hy
  have b := h.lower (-(s/2)) y
  rw [hy] at b
  have e : (op (h.cayley s) - 1 - s • H) x = (s^2/2) • H (H y) := by
    change h.cayley s x - x - s • H x = _
    rw [← hy,h.cayley_apply,shift_apply,shift_apply,map_add,map_smul]
    module
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul (by nlinarith [sq_nonneg s]) ((h.contract _).trans ((h.contract _).trans b))
    (norm_nonneg _) (sq_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations
