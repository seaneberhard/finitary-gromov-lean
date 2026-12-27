/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalDiagonal

/-! Control the good and mixed quadratic terms in a large singular direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}


theorem small_direction (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (half : 2*finrank ℝ Q ≤ finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q (op X) a)
    (gap : 4*‖vec (offset X)‖^2+32*dR E*a < dR E*‖offset X‖^2)
    (h : x ∈ Qᗮ) :
    2*‖offset X x‖^2 ≤ ‖offset X‖^2*‖x‖^2 := by
  by_cases z : x = 0
  · simp [z]
  have d := norm_pos_iff.mpr z
  have m : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ d.ne']
  have e := uniform_move s f dim half p c (Qᗮ.smul_mem _ h) m
  have g : 0 < dR E := by unfold dR; exact_mod_cast (by omega : 0 < finrank ℝ E)
  apply le_of_mul_le_mul_left _ g
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow] at e
  have b := mul_le_mul_of_nonneg_right e (sq_nonneg ‖x‖)
  field_simp at b
  linarith only [b,mul_le_mul_of_nonneg_right gap.le (sq_nonneg ‖x‖)]

theorem mixed_direction (s : ScalarList J K) (f : forbidden J K Q = Q)
    (p : 0 ≤ a) (c : GoodColumns J K Q (op X) a) (w : GoodColumns J K Q (adjoint (op X)) a)
    (h : x ∈ Qᗮ) (k : y ∈ Q) (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ⟪offset X y,offset X x⟫ ≤ 8*a := by
  have r := field_free (Q:=Q) s (x:=x) (by rwa [f])
  have t : y ∈ (fieldLine J K x)ᗮ := orthogonal_le r (by rwa [orthogonal_orthogonal])
  have b := (abs_le.mp (off_bound p c r t (u.trans (by norm_num)) (v.trans (by norm_num)))).1
  have d := (abs_le.mp (off_bound p w r t (u.trans (by norm_num)) (v.trans (by norm_num)))).1
  rw [adjoint_inner_left,real_inner_comm] at d
  have z : ⟪y,x⟫ = 0 := (mem_orthogonal _ _).mp h y k
  change ⟪X y-y,X x-x⟫ ≤ _
  rw [inner_sub_left,inner_sub_right,inner_sub_right,X.inner_map_map,z,real_inner_comm (X x) y]
  change -(4*a) ≤ ⟪X x,y⟫ at b
  change -(4*a) ≤ ⟪X y,x⟫ at d
  linarith only [b,d]

end Front
end BGT.Gap.Power.Rotations
