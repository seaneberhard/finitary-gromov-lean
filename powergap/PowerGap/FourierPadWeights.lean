/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadKernel

@[expose] public noncomputable section
namespace Growth.FourierPad

open Finset
open scoped ComplexConjugate

variable {s N i j r : ℕ} {ζ : ℂ} {D : Finset ℕ} {δ : ℝ} {f : Fin N → ℂ}

/-! Correcting a set of nonzero Fourier modes costs at most their total mass. -/

theorem numerator (u : IsPrimitiveRoot ζ s) (sp : 0 < s) (z : ∀ i ∈ D, 0 < i ∧ i < s)
    (f : Fin N → ℂ) (hj : j < s) :
    ∑ x ∈ range s, (∑ i ∈ D, moment f i * conj ((ζ^x)^i)) * (ζ^x)^j =
      (if j ∈ D then moment f j else 0)*s := by
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ D, (if i=j then moment f i * (s:ℂ) else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [← mul_sum,character u sp (z i hi).2 hj]
      split <;> simp
    _ = _ := by simp

theorem fourier (u : IsPrimitiveRoot ζ s) (sp : 0 < s) (z : ∀ i ∈ D, 0 < i ∧ i < s)
    (f : Fin N → ℂ) (hj : j < s) :
    ∑ x ∈ range s, baseWeight s ζ D f x * (ζ^x)^j =
      (if 0=j then (N:ℂ) else 0) - if j ∈ D then moment f j else 0 := by
  have h : (s:ℂ) ≠ 0 := by exact_mod_cast sp.ne'
  simp only [baseWeight,div_mul_eq_mul_div,sub_mul]
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,sum_sub_distrib,← mul_sum,sum_constant u sp hj,numerator u sp z f hj]
  rw [sub_div,mul_div_cancel_right₀ _ h]
  split <;> simp [h]

theorem total (u : IsPrimitiveRoot ζ s) (sp : 0 < s) (z : ∀ i ∈ D, 0 < i ∧ i < s)
    (f : Fin N → ℂ) :
    ∑ x ∈ range s, (baseWeight s ζ D f x).re = (N:ℝ) := by
  have n : 0 ∉ D := fun h => (Nat.lt_irrefl 0) (z 0 h).1
  rw [← Complex.re_sum]
  simpa [n] using congrArg Complex.re (fourier u sp z f sp)

theorem positive (u : IsPrimitiveRoot ζ s) (sp : 0 < s)
    (mass : ∑ j ∈ D, ‖moment f j‖ ≤ (N:ℝ)) (x : ℕ) :
    0 ≤ (baseWeight s ζ D f x).re := by
  have c := Complex.norm_eq_one_of_pow_eq_one u.pow_eq_one sp.ne'
  have e : (∑ j ∈ D, moment f j * conj ((ζ^x)^j)).re ≤ (N:ℝ) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    simpa only [norm_mul,RCLike.norm_conj,norm_pow,c,one_pow,mul_one] using mass
  unfold baseWeight
  rw [← Complex.ofReal_natCast s,Complex.div_ofReal_re,Complex.sub_re,Complex.natCast_re]
  exact div_nonneg (sub_nonneg.mpr e) (by positivity)

theorem residual (u : IsPrimitiveRoot ζ s) (sp : 0 < s) (z : ∀ i ∈ D, 0 < i ∧ i < s)
    (dp : 0 ≤ δ) (good : ∀ j : ℕ, 0 < j → j < s → 2*j ≠ s → j ∉ D → ‖moment f j‖ ≤ δ)
    (p : 0 < j) (h : j < s) (a : 2*j ≠ s) :
    ‖moment f j + ∑ x ∈ range s, baseWeight s ζ D f x * (ζ^x)^j‖ ≤ δ := by
  rw [fourier u sp z f h,ite_eq_right p.ne]
  by_cases b : j ∈ D
  · simpa only [ite_eq_left b,zero_sub,add_neg_cancel,norm_zero] using dp
  rw [ite_eq_right b,sub_zero,add_zero]
  exact good j p h a b

end Growth.FourierPad
end
