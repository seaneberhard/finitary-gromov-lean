/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSampleLower

/-! Control the codimension of the space on which a sample is visible. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {O : E →L[ℝ] E}

theorem FieldData.visible (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^81122800))) (stop : k+1 ≤ t)
    (c : Covariance W) (h : Spread (t^53935000) W)
    (fix : Fixed (relatives u B) id W (clockAt t η k))
    (rk : finrank ℝ P ≤ t^53935000)
    (sym : O.toLinearMap.IsSymmetric)
    (sm : ‖vec O‖^2 * power t 516 ≤ (finrank ℝ E:ℝ))
    (eq : O = (finrank ℝ E:ℝ) • (Pᗮ.starProjection*(W-M)*Pᗮ.starProjection)) :
    Visible t M := by
  have b := z.big
  have p : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  obtain ⟨H,dim,lo⟩ := z.spread_lower keep stop c h fix
  obtain ⟨C,a,g⟩ := discarded (by omega : 6000001 ≤ t) sym sm
  let F := Hᗮ ⊔ P ⊔ C
  refine ⟨Fᗮ,?_,fun x hx => ?_⟩
  · rw [orthogonal_orthogonal]
    have m := (add_rank_bound (Hᗮ ⊔ P) C).trans
      (Nat.add_le_add_right (add_rank_bound Hᗮ P) _)
    exact (Nat.mul_le_mul_right _ m).trans (sample_fit b z.high dim.le rk a)
  have le : Hᗮ ≤ F := le_sup_left.trans le_sup_left
  have hl := orthogonal_le le hx
  rw [orthogonal_orthogonal] at hl
  have hp := orthogonal_le (show P ≤ F from le_sup_right.trans le_sup_left) hx
  have hc := orthogonal_le (show C ≤ F from le_sup_right) hx
  exact (sample_lower p (lo _ hl) hp hc g eq).trans
    (mul_le_mul_of_nonneg_right (probe_headroom b z.dim) (norm_nonneg _))

end Front
end BGT.Gap.Power.Rotations
