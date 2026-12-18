/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaintEnergy
public import PowerGap.FifthProduct

/-! Expanding the five sums gives products on disjoint supports, even when a summand uses two slots. -/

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

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] in
theorem paint_product_le (f : J → Fin 5) (pd : 0 ≤ δ)
    (distinct : ∀ i j k l m,
      Disjoint (S i) (S j) → Disjoint (S i) (S k) → Disjoint (S j) (S k) →
      Disjoint (S i) (S l) → Disjoint (S j) (S l) → Disjoint (S k) (S l) →
      Disjoint (S i) (S m) → Disjoint (S j) (S m) → Disjoint (S k) (S m) →
      Disjoint (S l) (S m) → ‖A i * (A j * (A k * (A l * A m)))‖ ≤ δ) :
    ‖(∑ i ∈ colorCell S 0 f, A i) * ((∑ j ∈ colorCell S 1 f, A j) *
      ((∑ k ∈ colorCell S 2 f, A k) * ((∑ l ∈ colorCell S 3 f, A l) *
      ∑ m ∈ colorCell S 4 f, A m)))‖ ≤ (Fintype.card I:ℝ)^5*δ := by
  simp only [sum_mul,mul_sum]
  refine le_trans ?_ (show (∑ _m ∈ colorCell S 4 f, ∑ _l ∈ colorCell S 3 f,
    ∑ _k ∈ colorCell S 2 f, ∑ _j ∈ colorCell S 1 f, ∑ _i ∈ colorCell S 0 f, δ) ≤
    (Fintype.card I:ℝ)^5*δ from ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => distinct i j k l m
      (color_disjoint (by decide) hi hj) (color_disjoint (by decide) hi hk)
      (color_disjoint (by decide) hj hk) (color_disjoint (by decide) hi hl)
      (color_disjoint (by decide) hj hl) (color_disjoint (by decide) hk hl)
      (color_disjoint (by decide) hi hm) (color_disjoint (by decide) hj hm)
      (color_disjoint (by decide) hk hm) (color_disjoint (by decide) hl hm))
  simp only [sum_const,nsmul_eq_mul]
  rw [show (Fintype.card I:ℝ)^5*δ = (Fintype.card I:ℝ)*(Fintype.card I*
    (Fintype.card I*(Fintype.card I*(Fintype.card I*δ)))) by ring]
  gcongr <;> exact card_le_univ _

end Sketch
end BGT.Gap.Power.Rotations
