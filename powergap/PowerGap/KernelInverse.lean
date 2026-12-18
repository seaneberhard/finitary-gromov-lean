/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWord

/-! Finite interpolation by a nearly diagonal matrix with control of the sum of absolute coefficients. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {D : Type} [Fintype D] {A : D → D → ℂ} {δ : ℝ}

def evalMatrix (A : D → D → ℂ) : (D → ℂ) →ₗ[ℂ] (D → ℂ) where
  toFun c b := ∑ a, c a * A a b
  map_add' c d := by ext1 b; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r c := by ext1 b; simp [mul_assoc,mul_sum]

theorem eval_close (diag : ∀ i, A i i = 1) (off : ∀ i j, i ≠ j → ‖A i j‖ ≤ δ)
    (dn : 0 ≤ δ) (c : D → ℂ) :
    (∑ b, ‖c b‖) ≤ (∑ b, ‖evalMatrix A c b‖) +
      (∑ b, ‖c b‖) * (Fintype.card D * δ) := by
  have step (b : D) : ‖c b‖ ≤ ‖evalMatrix A c b‖ + ∑ a, ‖c a‖*δ := by
    have e : c b - evalMatrix A c b =
        ∑ a, ((if a = b then c a else 0) - c a*A a b) := by
      rw [sum_sub_distrib]
      simp [evalMatrix]
    refine (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans ?_))
    rw [e]
    refine norm_sum_le_of_le _ ?_
    intro a _
    by_cases h : a = b
    · subst a
      simp [diag,mul_nonneg (norm_nonneg _) dn]
    rw [ite_eq_right h,zero_sub,norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_left (off a b h) (norm_nonneg _)
  refine (sum_le_sum (s := univ) (fun b _ => step b)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
  ring

theorem eval_injective (diag : ∀ i, A i i = 1) (off : ∀ i j, i ≠ j → ‖A i j‖ ≤ δ)
    (dn : 0 ≤ δ) (small : Fintype.card D * δ < 1) :
    Function.Injective (evalMatrix A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have h := eval_close diag off dn c
  simp only [hc,Pi.zero_apply,norm_zero,sum_const_zero,zero_add] at h
  have zero : (∑ i, ‖c i‖) ≤ 0 := le_of_not_gt fun p =>
    (mul_lt_of_lt_one_right p small).not_ge h
  ext1 i
  exact norm_le_zero_iff.mp ((single_le_sum (fun _ _ => norm_nonneg _) (mem_univ i)).trans zero)

theorem interpolate (diag : ∀ i, A i i = 1) (off : ∀ i j, i ≠ j → ‖A i j‖ ≤ δ)
    (dn : 0 ≤ δ) (a : D) {b : ℝ} (bp : 0 < b) (small : b*(Fintype.card D * δ) ≤ b-1) :
    ∃ c : D → ℂ, (∑ i, ‖c i‖) ≤ b ∧
      ∀ j, ∑ i, c i * A i j = if j = a then 1 else 0 := by
  have d : Fintype.card D * δ < 1 := by
    apply lt_of_mul_lt_mul_left _ bp.le
    linarith only [small]
  have f := LinearMap.injective_iff_surjective.mp (eval_injective diag off dn d)
  obtain ⟨c,hc⟩ := f (fun j => if j = a then 1 else 0)
  refine ⟨c,?_,fun j => congrFun hc j⟩
  have h := eval_close diag off dn c
  rw [hc] at h
  have e : ∑ i : D, ‖if i = a then (1:ℂ) else 0‖ = 1 := by simp [apply_ite norm]
  rw [e] at h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr d)
  linarith only [h,small]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
