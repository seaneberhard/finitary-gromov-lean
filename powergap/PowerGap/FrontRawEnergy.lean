/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontForbidCuts

/-! A Hilbert--Schmidt bound for the energy of arbitrary mixtures with unit weight. -/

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


theorem raw_gram (x : A₀ → E) :
    ‖raw x‖^2 = ∑ i, ∑ j, ⟪x j,x i⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,raw_inner]
  exact sum_congr rfl fun _ _ => raw_energy _ _

theorem raw_unit {x : A₀ → E} (en : ∑ i, ‖x i‖^2 ≤ 1) :
    ‖raw x‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (raw_sq x).trans ((mul_le_of_le_one_right (norm_nonneg _) en).trans (raw_small x en))

theorem weighted_energy {x : A₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ → E}
    (ex : ∑ i, ‖x i‖^2 ≤ 1) (ec : ∑ j, ∑ i, c j i ^ 2 ≤ 1)
    (form : ∀ j, y j = ∑ i, c j i • x i) :
    (∑ j, ‖y j‖^2)^2 ≤ ‖raw y‖ := by
  have eq : ∑ j, ‖y j‖^2 = ∑ p : B₀ × A₀, c p.1 p.2 * ⟪x p.2,y p.1⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [form j]
    simp only [sum_inner,real_inner_smul_left]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : B₀ × A₀ => c p.1 p.2)
    (fun p => ⟪x p.2,y p.1⟫)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) ec).trans ?_
  simp_rw [← raw_energy,← raw_inner]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (raw_unit ex))

end Front
end BGT.Gap.Power.Rotations
