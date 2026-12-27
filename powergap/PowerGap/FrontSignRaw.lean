/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSignLoss

/-! The first marginal has the original mass. Set the joint variance target. -/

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


variable {Ω : Type} [Fintype Ω]

theorem raw_total (v : Ω → E) {D : Type} [Fintype D] (f : OrthonormalBasis D ℝ E) :
    ∑ i, ⟪mat (raw v) (f i),f i⟫ = ∑ j, ‖v j‖^2 := by
  simp only [raw_energy]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e := (norm_quad f (v j) 1).symm
  simp only [one_mul] at e
  exact (sum_congr rfl fun i _ => congrArg (fun z : ℝ => z^2)
    (real_inner_comm (f i) (v j))).trans e

theorem raw_cov {v : Ω → E} (en : ∑ j, ‖v j‖^2 ≤ 1) : Covariance (mat (raw v)) := by
  refine ⟨raw_symm _,fun x => ?_,fun f => (raw_total v f).le.trans en⟩
  rw [raw_energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem variance_budget (big : 120000000 ≤ t) (dp : 0 < a) (loss : a*b ≤ (power t 517)⁻¹) :
    b ≤ (a*power t 516)⁻¹/2 := by
  have h : 6000001 ≤ t := by omega
  have cp := power_pos h 516
  have m : 2*power t 516 ≤ power t 517 := by
    rw [power,power,pow_succ' t 516,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ t)) (by positivity)
  have u := loss.trans (inv_anti₀ (by positivity) m)
  rw [← one_div,le_div_iff₀ (by positivity)] at u
  rw [le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ (by positivity)]
  linarith only [u]

end Front
end BGT.Gap.Power.Rotations
