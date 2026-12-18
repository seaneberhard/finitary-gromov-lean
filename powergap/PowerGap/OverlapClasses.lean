/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OverlapSum

/-! Split intersecting pairs into two symmetric classes with different bounds. -/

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

theorem overlap_classes (N M : I → Finset I) {r u : ℕ}
    (card : ∀ i, (N i).card ≤ r) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (small : ∀ i, (M i).card ≤ u) (rev : ∀ i j, j ∈ M i ↔ i ∈ M j)
    (g : I → ℝ) (gp : ∀ i, 0 ≤ g i) (f : I → I → ℝ) (pd : 0 ≤ δ)
    (tp : 0 ≤ θ)
    (near : ∀ i j, 2*f i j ≤ g i+g j)
    (mid : ∀ i j, j ∈ N i → j ∉ M i → 2*f i j ≤ θ*(g i+g j))
    (far : ∀ i j, j ∉ N i → f i j ≤ δ) :
    ∑ i, ∑ j, f i j ≤ (↑u+θ*r)*(∑ i, g i)+(Fintype.card I:ℝ)^2*δ := by
  have a (i j : I) : 2*f i j ≤
      ((if j ∈ M i then g i else 0)+(if i ∈ M j then g j else 0))+
        θ*((if j ∈ N i then g i else 0)+(if i ∈ N j then g j else 0))+2*δ := by
    by_cases e : j ∈ M i
    · simp only [ite_eq_left e,ite_eq_left ((rev i j).mp e)]
      have v : 0 ≤ (if j ∈ N i then g i else 0) := by split <;> simp [gp]
      have w : 0 ≤ (if i ∈ N j then g j else 0) := by split <;> simp [gp]
      linarith only [near i j,pd,mul_nonneg tp (add_nonneg v w)]
    simp only [ite_eq_right e,ite_eq_right (mt (rev i j).mpr e)]
    by_cases h : j ∈ N i
    · simp only [ite_eq_left h,ite_eq_left ((sym i j).mp h)]
      linarith only [mid i j h e,pd]
    simp only [ite_eq_right h,ite_eq_right (mt (sym i j).mpr h)]
    linarith only [far i j h]
  have z := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => a i j
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at z
  have b := nearby_total N card g gp
  have b' := nearby_total M small g gp
  have d : ∑ i, ∑ j, (if i ∈ N j then g j else 0) ≤ (r:ℝ)*∑ j, g j := by
    rw [sum_comm]; exact b
  have d' : ∑ i, ∑ j, (if i ∈ M j then g j else 0) ≤ (u:ℝ)*∑ j, g j := by
    rw [sum_comm]; exact b'
  linarith only [z,b',d',mul_le_mul_of_nonneg_left b tp,mul_le_mul_of_nonneg_left d tp]

end Sketch
end BGT.Gap.Power.Rotations
