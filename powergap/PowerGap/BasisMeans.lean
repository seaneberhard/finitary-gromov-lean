/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RandomPotential
public import PowerGap.Cooling

/-! Finite vector averages and Gaussian integration, in a form that can be combined before choosing the penalty. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type} [Fintype I] {v w : I → E} {f g : F → E} {c : ℝ}

def vAvg (v : I → E) := (Fintype.card I:ℝ)⁻¹ • ∑ i, v i

theorem vAvg_inner (v : I → E) (x : E) :
    ⟪vAvg v,x⟫ = univ.expect (fun i => ⟪v i,x⟫) := by
  rw [vAvg,real_inner_smul_left,sum_inner,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem vAvg_sub (v w : I → E) :
    vAvg v - vAvg w = vAvg (fun i => v i-w i) := by
  rw [vAvg,vAvg,vAvg,sum_sub_distrib,smul_sub]

theorem vAvg_le [Nonempty I] (le : ∀ i, ‖v i‖ ≤ c) : ‖vAvg v‖ ≤ c := by
  have p : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [vAvg,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_le_iff₀ p]
  exact (norm_sum_le _ _).trans ((sum_le_sum (s := univ) (fun i _ => le i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

theorem vAvg_const [Nonempty I] (x : E) : vAvg (fun _ : I => x) = x := by
  have p : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [vAvg,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ p.ne']

theorem vAvg_map (v : I → E) (R : Rot E) :
    R (vAvg v) = vAvg (fun i => R (v i)) := by simp only [vAvg,map_smul,map_sum]

variable [MeasurableSpace F] {ρ : Measure F} [CompleteSpace E]

theorem inner_avg (h : Integrable f ρ) (x : E) :
    ⟪∫ y, f y ∂ρ,x⟫ = ∫ y, ⟪f y,x⟫ ∂ρ := by
  rw [real_inner_comm,← integral_inner h]
  exact integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem unit_integrable [IsProbabilityMeasure ρ] (m : AEStronglyMeasurable f ρ)
    (le : ∀ x, ‖f x‖ ≤ c) : Integrable f ρ :=
  (integrable_const c).mono' m (.of_forall le)

omit [CompleteSpace E] in
theorem integral_uniform [IsProbabilityMeasure ρ] (le : ∀ x, ‖f x‖ ≤ c) :
    ‖∫ y, f y ∂ρ‖ ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (μ := ρ) (.of_forall le)

omit [CompleteSpace E] in
theorem integral_difference [IsProbabilityMeasure ρ] (a : Integrable f ρ)
    (b : Integrable g ρ) (le : ∀ x, ‖f x-g x‖ ≤ c) :
    ‖(∫ y, f y ∂ρ) - ∫ y, g y ∂ρ‖ ≤ c := by
  rw [← integral_sub a b]
  exact integral_uniform le

end Sketch
end BGT.Gap.Power.Rotations
