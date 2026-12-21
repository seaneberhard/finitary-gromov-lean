/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkGrid

/-! Nonnegativity survives truncation on the chosen circle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem sum_positive (p : 0 < m) (q : ‖z‖ ≤ 1) (small : (m:ℝ)*‖z‖^m ≤ 1/8) :
    0 ≤ 1 + (∑ j ∈ range m, z^(j+1)).re := by
  let a := ∑ j ∈ range m, z^(j+1)
  have x : ‖a‖ ≤ (m:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum fun j (_ : j ∈ range m) =>
      show ‖z^(j+1)‖ ≤ 1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) q)
  have z₀ : z*(1+a)-a = z^(m+1) := by
    have f : a = z*∑ j ∈ range m, z^j := by simp only [a,pow_succ',mul_sum]
    rw [f,show z*(1+z*∑ j ∈ range m, z^j)-(z*∑ j ∈ range m, z^j) =
      z*(1+(∑ j ∈ range m, z^j)*(z-1)) by ring, geom_sum_mul,add_sub_cancel,pow_succ']
  have e := norm_sub_norm_le a (z*(1+a))
  rw [norm_sub_rev,z₀,norm_pow,norm_mul] at e
  have y : ‖a‖-‖1+a‖ ≤ ‖z‖^m :=
    (sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg _) q) ‖a‖).trans
      (e.trans (pow_le_pow_of_le_one (norm_nonneg _) q (by omega)))
  have b : ‖a‖+‖1+a‖ ≤ 3*(m:ℝ) := by
    have f := norm_add_le (1:ℂ) a
    rw [norm_one] at f
    linarith only [f,x,show 1 ≤ (m:ℝ) by exact_mod_cast p]
  have h := mul_le_mul y b (by positivity) (by positivity)
  have g : ‖1+a‖^2 = 1+2*a.re+‖a‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    ring
  change 0 ≤ 1 + a.re
  linarith only [g,h,small]

end BGT.Gap.Power.Rotations.Sketch.Bulk
