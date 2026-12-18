/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignDirections

/-! Finite averages in a real Hilbert space, paired with vectors and interchanged with Gaussian integration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open MeasureTheory InnerProductSpace
variable {J : Type} [Fintype J] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def finiteAvg (f : J → E) := (Fintype.card J:ℝ)⁻¹ • ∑ i, f i

theorem finiteAvg_inner (f : J → E) (z : E) :
    ⟪finiteAvg f,z⟫ = univ.expect fun i => ⟪f i,z⟫ := by
  rw [finiteAvg,real_inner_smul_left,sum_inner,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem inner_finiteAvg (f : J → E) (z : E) :
    ⟪z,finiteAvg f⟫ = univ.expect fun i => ⟪z,f i⟫ := by
  rw [finiteAvg,real_inner_smul_right,inner_sum,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem finiteAvg_norm (f : J → E) :
    ‖finiteAvg f‖^2 = univ.expect fun i => univ.expect fun j => ⟪f i,f j⟫ := by
  rw [← real_inner_self_eq_norm_sq,finiteAvg_inner]
  simp only [inner_finiteAvg]

theorem finiteAvg_sub [Nonempty J] (f : J → E) (x : E) :
    finiteAvg (fun i => f i-x) = finiteAvg f-x := by
  rw [finiteAvg,sum_sub_distrib,smul_sub,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  rfl

theorem finiteAvg_small (f : J → E) (b : ∀ i, ‖f i‖ ≤ 1) :
    ‖finiteAvg f‖ ≤ 1 := by
  rw [finiteAvg,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Fintype.card J:ℝ)⁻¹)]
  have p : ‖∑ i, f i‖ ≤ (Fintype.card J:ℝ) :=
    (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => b i)).trans_eq (by simp))
  refine (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (Fintype.card J:ℝ)⁻¹)).trans ?_
  by_cases e : (Fintype.card J:ℝ) = 0
  · simp [e]
  rw [inv_mul_cancel₀ e]

theorem expect_int {f : J → Ω → ℝ} (m : ∀ i, Integrable (f i) μ) :
    Integrable (fun p => univ.expect fun i => f i p) μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun i _ => m i).div_const _

theorem average_integral {f : J → Ω → ℝ} (m : ∀ i, Integrable (f i) μ) :
    (∫ p, univ.expect (fun i => f i p) ∂μ) =
      univ.expect fun i => ∫ p, f i p ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun i _ => m i)]

theorem vector_variance {v : J → Ω → E}
    (m : ∀ i j, Integrable (fun p => ⟪v i p,v j p⟫) μ) :
    (∫ p, ‖finiteAvg (fun i => v i p)‖^2 ∂μ) =
      univ.expect fun i => univ.expect fun j => ∫ p, ⟪v i p,v j p⟫ ∂μ := by
  simp only [finiteAvg_norm]
  rw [average_integral (fun i => expect_int (m i))]
  simp only [average_integral (m _)]

end Sketch
end BGT.Gap.Power.Rotations
