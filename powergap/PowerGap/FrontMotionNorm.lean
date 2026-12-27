/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandMetric

/-! The matrix gauge equals the operator distance on the whole space and on each band. -/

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

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]


theorem motion_norm (g h : BandGroup e π₀) :
    (bandMotion e π₀).ambient.d g h = ‖bandOp e π₀ g - bandOp e π₀ h‖ := by
  apply le_antisymm
  · exact band_distance_up g h _ (norm_nonneg _) (fun x _ => (bandOp e π₀ g - bandOp e π₀ h).le_opNorm x)
  apply opNorm_le_bound _ ((bandMotion e π₀).distance_nn univ _ _)
  intro x
  apply band_distance_low
  rw [← chart_axis]
  intro i w
  exact False.elim (w (mem_univ _))

theorem motion_restrict (g h : BandGroup e π₀) (b : κ) :
    ((bandMotion e π₀).gauge (motion_stable e π₀ b)).d g h = ‖op (g b)-op (h b)‖ := by
  apply le_antisymm
  · apply band_distance_up g h _ (norm_nonneg _)
    intro x hx
    let v : axis e (bandSet π₀ b) := ⟨x,hx⟩
    change ‖bandOp e π₀ g (v:E)-bandOp e π₀ h (v:E)‖ ≤ _
    rw [band_op_on,band_op_on]
    exact (op (g b)-op (h b)).le_opNorm v
  · apply opNorm_le_bound _ ((bandMotion e π₀).distance_nn _ _ _)
    intro v
    have a := band_distance_low g h _ v.prop
    rw [band_op_on,band_op_on] at a
    exact a

theorem motion_square (g h : BandGroup e π₀) :
    (bandMotion e π₀).square g h = ‖vec (bandOp e π₀ g - bandOp e π₀ h)‖^2 := by
  rw [RealBlocks.Motion.by_cols,vec_norm e]
  apply sum_congr rfl
  intro i _
  have c : Pi.single i (1:ℝ) = chart e (e i) := by
    ext j
    simp only [Pi.single_apply,chart,orthonormal_iff_ite.mp e.orthonormal]
  rw [RealBlocks.Motion.colError,c,motion_chart,motion_chart,chart_sub,mag_chart,sub_apply]

end Front
end BGT.Gap.Power.Rotations
