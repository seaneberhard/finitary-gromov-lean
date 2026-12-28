/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadRound

@[expose] public noncomputable section
namespace Growth.FourierPad

open Finset
open scoped ComplexConjugate

variable {s N i j r : ℕ} {ζ : ℂ} {D : Finset ℕ} {δ : ℝ} {f : Fin N → ℂ}

theorem roundedError (w : ℕ → ℝ) (m : ℕ → ℕ)
    (e : (∑ x ∈ range s, |(m x:ℝ)-w x|) ≤ 2*s)
    (hu : ‖ζ‖ = 1) (j : ℕ) :
    ‖(∑ x ∈ range s, (m x:ℂ)*(ζ^x)^j) - ∑ x ∈ range s, (w x:ℂ)*(ζ^x)^j‖ ≤ 2*s := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum ?_).trans e
  intro x _
  rw [← sub_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,norm_mul,norm_pow,
    norm_pow,hu,one_pow,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem correction (sp : 0 < s) (hs : ∀ i, f i^s = 1)
    (z : ∀ i ∈ D, 0 < i ∧ i < s) (mass : ∑ j ∈ D, ‖moment f j‖ ≤ (N:ℝ))
    (dp : 0 ≤ δ) (good : ∀ j : ℕ, 0 < j → j < s → 2*j ≠ s → j ∉ D → ‖moment f j‖ ≤ δ) :
    ∃ g : Fin N → ℂ, (∀ i, g i^s = 1) ∧ ∀ j : ℕ, 0 < j → j < s → 2*j ≠ s →
      ‖moment f j + moment g j‖ ≤ δ + 2*s := by
  obtain ⟨ζ,u⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ s := ⟨_,Complex.isPrimitiveRoot_exp s sp.ne'⟩
  let w (x : ℕ) := (baseWeight s ζ D f x).re
  obtain ⟨m,e,err⟩ := integerMass sp w (positive u sp mass) (total u sp z f)
  obtain ⟨g,r,h⟩ := realize m e ζ
  refine ⟨g, ?_, ?_⟩
  · intro i
    obtain ⟨x,_,eq⟩ := r i
    rw [eq,← pow_mul,mul_comm,pow_mul,u.pow_eq_one,one_pow]
  intro j jp js half
  have h₁ := realMoment u sp hs z dp good jp js half
  have h₂ := roundedError w m err (Complex.norm_eq_one_of_pow_eq_one u.pow_eq_one sp.ne') j
  rw [← h j] at h₂
  have e₁ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [add_assoc,add_sub_cancel] at e₁
  exact e₁

theorem join (f g : Fin N → ℂ) (j : ℕ) :
    moment (Fin.append f g) j = moment f j + moment g j := by
  simp only [moment,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

end Growth.FourierPad
end
