/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSlotFixed

/-! Domination for the compressed Gram sum over any subfamily. -/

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


theorem slot_norm (p : 0 ≤ a) (bound : ∀ x, ⟪slotCov u w x,x⟫ ≤ a*‖x‖^2) :
    ‖slotCov u w‖ ≤ a := by
  obtain ⟨b,l,d⟩ := exists_diagonal (slot_symm u w)
  apply diagonal_bound b b _ l d.eval p
  intro i
  rw [← diag_entry d]
  refine ⟨?_,?_⟩
  · rw [slot_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  simpa only [b.orthonormal.norm_eq_one,one_pow,mul_one] using bound (b i)

theorem slot_dominate {z : Ω → (E →L[ℝ] F)}
    (p : 0 ≤ a) (sub : v ⊆ u)
    (bound : ∀ x ∈ Q, ⟪slotCov u w x,x⟫ ≤ a*‖x‖^2)
    (le : ∀ i ∈ v, ∀ x, ‖z i x‖ ≤ ‖w i (Q.starProjection x)‖) :
    ‖slotCov v z‖ ≤ a := by
  apply slot_norm p
  intro x
  have f := bound _ (proj_mem Q x)
  rw [slot_sq] at f ⊢
  have l := sum_le_sum (s:=v) (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (le i hi x) 2)
  exact l.trans ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    (f.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
       (Q.norm_starProjection_apply_le _) 2) p)))

theorem slot_rg (v : Finset Ω) (z : Ω → (E →L[ℝ] E)) :
    slotCov v z = ∑ i ∈ v, rg (z i) := rfl

theorem slot_lg (v : Finset Ω) (z : Ω → (E →L[ℝ] E)) :
    slotCov v (fun i => adjoint (z i)) = ∑ i ∈ v, lg (z i) := by
  rw [slot_rg]
  simp only [rg,lg,adjoint_adjoint]


end Front
end BGT.Gap.Power.Rotations
