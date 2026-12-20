/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWord

/-! Leave room for rounding the list before testing all its powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B]

theorem robust_real_part (f : B → ℝ) (unit : ∀ i, |f i| ≤ 1)
    (small : |∑ i, f i| ≤ Fintype.card B / (100:ℝ))
    (big : (Fintype.card B : ℝ) / 2 ≤ ∑ i, (f i)^2) :
    Fintype.card B ≤ 32 * (univ.filter fun i => 3/16 ≤ f i).card := by
  have pt (i : B) : (f i)^2 + f i ≤ 1/4 + if 3/16 ≤ f i then 2 else 0 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (unit i)
    split_ifs with h
    · nlinarith
    nlinarith
  have e := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [sum_add_distrib,sum_add_distrib,sum_ite,sum_const_zero,add_zero,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at e
  suffices (Fintype.card B : ℝ) ≤ 32 * (univ.filter fun i => 3/16 ≤ f i).card by
    exact_mod_cast this
  linarith only [e,big,(abs_le.mp small).1, Nat.cast_nonneg (α := ℝ) (Fintype.card B)]

theorem robust_real_parts (z : B → ℂ) (f : B → ℝ) (unit : ∀ i, |f i| ≤ 1)
    (small : |∑ i, f i| ≤ Fintype.card B / (100:ℝ))
    (big : (Fintype.card B : ℝ) / 2 ≤ ∑ i, (f i)^2)
    (lip : ∀ i j, f i - f j ≤ ‖z i - z j‖) :
    ∃ s : Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(s q).card) ∧
      ∀ i ∈ s true, ∀ j ∈ s false, 3/8 ≤ ‖z i - z j‖ := by
  refine ⟨fun q => if q then univ.filter (fun i => 3/16 ≤ f i)
    else univ.filter (fun i => 3/16 ≤ -f i),?_,?_⟩
  · rintro (_|_)
    · exact robust_real_part (fun i => -f i) (by simpa using unit) (by simpa using small) (by simpa using big)
    exact robust_real_part f unit small big
  intro i hi j hj
  simp at hi hj
  linarith only [hi,hj,lip i j]

theorem robust_circle_parts (z : B → ℂ) (unit : ∀ i, ‖z i‖ = 1)
    (small : ‖∑ i, z i‖ ≤ Fintype.card B / (100:ℝ)) :
    ∃ s : Bool → Finset B, (∀ q, Fintype.card B ≤ 32*(s q).card) ∧
      ∀ i ∈ s true, ∀ j ∈ s false, 3/8 ≤ ‖z i - z j‖ := by
  have e : (∑ i, (z i).re^2) + (∑ i, (z i).im^2) = Fintype.card B := by
    rw [← sum_add_distrib]
    have pt (i : B) : (z i).re^2 + (z i).im^2 = 1 := by
      rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,unit,one_pow]
    simp [pt]
  by_cases h : (Fintype.card B : ℝ)/2 ≤ ∑ i, (z i).re^2
  · refine robust_real_parts z (fun i => (z i).re)
      (fun i => (Complex.abs_re_le_norm _).trans (unit i).le) ?_ h ?_
    · rw [← Complex.re_sum]
      exact (Complex.abs_re_le_norm _).trans small
    intro i j
    rw [← Complex.sub_re]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  refine robust_real_parts z (fun i => (z i).im)
    (fun i => (Complex.abs_im_le_norm _).trans (unit i).le) ?_ (by linarith) ?_
  · rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans small
  intro i j
  rw [← Complex.sub_im]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
