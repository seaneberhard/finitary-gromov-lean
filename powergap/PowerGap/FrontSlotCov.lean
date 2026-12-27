/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOneSlot

/-! A family of rectangular matrices gives a one-slot covariance by summing its right Gram matrices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}


def slotCov (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) : E →L[ℝ] E :=
  ∑ i ∈ u, (adjoint (w i)).comp (w i)

theorem slot_inner (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) (x y : E) :
    ⟪slotCov u w x,y⟫ = ∑ i ∈ u, ⟪w i x,w i y⟫ := by
  rw [slotCov,_root_.sum_apply,sum_inner]
  exact sum_congr rfl fun i _ => adjoint_inner_left _ _ _

theorem slot_sq (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) (x : E) :
    ⟪slotCov u w x,x⟫ = ∑ i ∈ u, ‖w i x‖^2 := by
  rw [slot_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem slot_symm (u : Finset Ω) (w : Ω → (E →L[ℝ] F)) :
    (slotCov u w).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪slotCov u w x,y⟫ = ⟪x,slotCov u w y⟫
  rw [real_inner_comm (slotCov u w y) x,slot_inner,slot_inner]
  exact sum_congr rfl fun _ _ => real_inner_comm _ _

theorem slot_cov (h : ∑ i ∈ u, ‖vec (w i)‖^2 ≤ 1) : Covariance (slotCov u w) := by
  refine ⟨slot_symm u w,?_,?_⟩
  · intro x
    rw [slot_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  intro b
  simp only [slot_sq]
  rw [sum_comm]
  simp only [vec_norm b] at h
  exact h


end Front
end BGT.Gap.Power.Rotations
