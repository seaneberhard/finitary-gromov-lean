/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThreeMass

/-! Exact scaling of the variance terms, the first covariance and the displacement. -/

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


variable {v : C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem scale_energy (r : ℝ) (v : C₀ → E) :
    ∑ i, ‖r • v i‖^2 = r^2 * ∑ i, ‖v i‖^2 := by
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_sum]

omit [FiniteDimensional ℝ E] in
theorem FrameBound.scale (h : FrameBound v a) (r : ℝ) :
    FrameBound (fun i => r • v i) (r^2*a) := by
  intro y
  simp only [real_inner_smul_left,mul_pow,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [Fintype C₀] in
theorem scale_purity (e : C₀ ≃ A₀ × B₀) (v : C₀ → E) (r : ℝ) :
    purity e (fun i => r • v i) = (r^2)^2 * purity e v := by
  let w : C₀ → E := fun i => r • v i
  have a (j : A₀ × A₀) : mixedRows e w w j = r^2 • mixedRows e v v j := by
    rw [mixedRows,mixedRows,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w,TensorProduct.smul_tmul,tmul_smul,smul_smul,sq]
  rw [← mixedMass_self,← mixedMass_self e v,mixedMass,mixedMass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [a,norm_smul,mul_pow,Real.norm_of_nonneg (sq_nonneg _)]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq D₀]
    {b₀ : OrthonormalBasis D₀ ℝ E} {u : (Ω → D₀) → E} {D : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem Steady.scale (h : Steady D b₀ u δ) (p : 0 ≤ a) :
    Steady D b₀ (fun i => a • u i) (a*δ) := by
  have e : pack (rowBasis Ω D₀) (fun i => a • u i) = a • pack (rowBasis Ω D₀) u := by
    simp only [pack,TensorProduct.smul_tmul,tmul_smul,smul_sum]
  intro U hu
  rw [motion,e,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg p,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h U hu) p

end Front
end BGT.Gap.Power.Rotations
