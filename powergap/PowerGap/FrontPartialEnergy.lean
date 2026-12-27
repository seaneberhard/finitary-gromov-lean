/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRawEnergy

/-! Tracing out one coordinate costs at most its dimension in squared Hilbert--Schmidt norm. -/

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


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


theorem trace_loss (y : B₀ × C₀ → E) :
    ‖raw (fun j => (WithLp.toLp 2 fun k => y (j,k) : Rows C₀ E))‖^2 ≤
    (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  classical
  rw [raw_gram,raw_gram,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun k j => ∑ l, ⟪y (j,l),y (i,k)⟫^2),mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : C₀ => (1:ℝ)) (fun k => ⟪y (j,k),y (i,k)⟫)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
  exact single_le_sum (f:=fun l => ⟪y (j,l),y (i,k)⟫^2)
    (fun _ _ => sq_nonneg _) (mem_univ k)

omit [FiniteDimensional ℝ E] in
theorem tuple_energy (y : B₀ × C₀ → E) :
    ∑ j, ‖(WithLp.toLp 2 fun k => y (j,k) : Rows C₀ E)‖^2 =
      ∑ p, ‖y p‖^2 := by
  rw [Fintype.sum_prod_type]
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply]

end Front
end BGT.Gap.Power.Rotations
