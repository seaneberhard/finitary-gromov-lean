/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OverlapSum

/-! Keep the diagonal separate, so that off-diagonal neighbors are charged at the improved rate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable [DecidableEq I]

theorem partial_overlap (N : I → Finset I) {r : ℕ} (card : ∀ i, (N i).card ≤ r)
    (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (g : I → ℝ) (gp : ∀ i, 0 ≤ g i) (f : I → I → ℝ) (pd : 0 ≤ δ)
    (tp : 0 ≤ θ)
    (diag : ∀ i, f i i ≤ g i) (near : ∀ i j, j ∈ N i → i ≠ j → 2*f i j ≤ θ*(g i+g j)) (far : ∀ i j, j ∉ N i → f i j ≤ δ) :
    ∑ i, ∑ j, f i j ≤ (1+θ*r)*(∑ i, g i)+(Fintype.card I:ℝ)^2*δ := by
  have a (i j : I) : 2*f i j ≤
      (if i = j then 2*g i else 0)+
        θ*((if j ∈ N i then g i else 0)+(if i ∈ N j then g j else 0))+2*δ := by
    by_cases e : i = j
    · subst j
      simp only [ite_true]
      have u : 0 ≤ (if i ∈ N i then g i else 0) := by split <;> simp [gp]
      linarith only [diag i,pd,mul_nonneg tp u]
    rw [ite_eq_right e]
    by_cases h : j ∈ N i
    · simp only [ite_eq_left h,ite_eq_left ((sym i j).mp h)]
      linarith only [near i j h e,pd]
    simp only [ite_eq_right h,ite_eq_right (mt (sym i j).mpr h)]
    linarith only [far i j h]
  have z := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => a i j
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at z
  have b := nearby_total N card g gp
  have d : ∑ i, ∑ j, (if i ∈ N j then g j else 0) ≤ (r:ℝ)*∑ j, g j := by
    rw [sum_comm]; exact b
  linarith only [z,mul_le_mul_of_nonneg_left b tp,mul_le_mul_of_nonneg_left d tp]

end Sketch
end BGT.Gap.Power.Rotations
