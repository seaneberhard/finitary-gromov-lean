/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakMotion

/-! A large singular direction is close to the exceptional space when the energy is too small. -/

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


theorem back_hs (Y : Rot E) (M : E →L[ℝ] E) : ‖vec (back Y M)‖ = ‖vec M‖ := by
  refine le_antisymm ?_ ?_
  · unfold back
    exact (vec_right_contraction _ (norm_op _)).trans
      (vec_left_contraction ((adjoint.norm_map _).le.trans (norm_op _)) _)
  have e : back Y⁻¹ (back Y M) = M := by
    rw [← back_chain,mul_inv_cancel,back,map_one,adjoint_one,one_mul,mul_one]
  have d : ‖vec (back Y⁻¹ (back Y M))‖ ≤ ‖vec (back Y M)‖ :=
    (vec_right_contraction _ (norm_op _)).trans
      (vec_left_contraction ((adjoint.norm_map _).le.trans (norm_op _)) _)
  rwa [e] at d

theorem offset_hs (Y X : Rot E) :
    ‖vec (offset (Y⁻¹*X*Y))‖ = ‖vec (offset X)‖ := by
  rw [offset,shift_back,back_hs]
  rfl

theorem PeakMotion.project (e : PeakMotion X v)
    (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E) (half : 2*finrank ℝ Q ≤ finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q (op X) a) (w : GoodColumns J K Q (adjoint (op X)) a)
    (gap : 4*‖vec (offset X)‖^2+32*dR E*a < dR E*‖offset X‖^2) :
    ‖Qᗮ.starProjection (‖offset X‖ • v)‖^2 ≤ 16*a := by
  let x := Qᗮ.starProjection v
  let y := Q.starProjection v
  have hx : x ∈ Qᗮ := Qᗮ.starProjection_apply_mem _
  have hy : y ∈ Q := Q.starProjection_apply_mem _
  have l := small_direction s f dim half p c gap hx
  have b := mixed_direction s f p c w hx hy
    ((Qᗮ.norm_starProjection_apply_le v).trans_eq e.1) ((Q.norm_starProjection_apply_le v).trans_eq e.1)
  have t : ⟪v,x⟫ = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq (x:=x)]
    exact (congrArg (fun u => ⟪v,u⟫) (starProjection_eq_self_iff.mpr hx)).symm.trans
      (inner_starProjection_left_eq_right Qᗮ v x).symm
  have r := e.2 x
  have id : y+x = v := starProjection_add_starProjection_orthogonal v
  rw [t] at r
  rw [show offset X v = offset X y + offset X x by rw [← map_add,id]] at r
  rw [inner_add_left,real_inner_self_eq_norm_sq] at r
  rw [map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow]
  change ‖offset X‖^2*‖x‖^2 ≤ _
  linarith only [r,l,b]

end Front
end BGT.Gap.Power.Rotations
