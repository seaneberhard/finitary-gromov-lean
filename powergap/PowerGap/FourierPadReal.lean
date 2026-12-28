/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadWeights

@[expose] public noncomputable section
namespace Growth.FourierPad

open Finset
open scoped ComplexConjugate

variable {s N i j r : ℕ} {ζ : ℂ} {D : Finset ℕ} {δ : ℝ} {f : Fin N → ℂ}

/-! Real parts of the corrections suffice, without a symmetry assumption on the exceptional set. -/

theorem reflect (u : IsPrimitiveRoot ζ s) (sp : 0 < s) (hs : ∀ i, f i^s = 1)
    (w : ℕ → ℂ) (hj : j ≤ s) :
    conj (moment f (s-j) + ∑ x ∈ range s, w x * (ζ^x)^(s-j)) =
      moment f j + ∑ x ∈ range s, conj (w x) * (ζ^x)^j := by
  have k (x : ℕ) : (ζ^x)^s = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,u.pow_eq_one,one_pow]
  simp only [moment,map_add,map_sum,map_mul]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [cyclic (f i) sp (hs i) hj, starRingEnd_self_apply]
  apply sum_congr rfl
  intro x _
  rw [cyclic (ζ^x) sp (k x) hj,starRingEnd_self_apply]

theorem realMoment (u : IsPrimitiveRoot ζ s) (sp : 0 < s) (hs : ∀ i, f i^s = 1)
    (z : ∀ i ∈ D, 0 < i ∧ i < s)
    (dp : 0 ≤ δ) (good : ∀ j : ℕ, 0 < j → j < s → 2*j ≠ s → j ∉ D → ‖moment f j‖ ≤ δ)
    (p : 0 < j) (h : j < s) (a : 2*j ≠ s) :
    ‖moment f j + ∑ x ∈ range s, ((baseWeight s ζ D f x).re:ℂ) * (ζ^x)^j‖ ≤ δ := by
  let w := baseWeight s ζ D f
  have h₁ := residual u sp z dp good p h a
  have h₂ := residual u sp z dp good (j:=s-j) (by omega) (by omega) (by omega)
  have h₃ : ‖moment f j + ∑ x ∈ range s, conj (w x) * (ζ^x)^j‖ ≤ δ := by
    rw [← reflect u sp hs w h.le,RCLike.norm_conj]
    exact h₂
  have e (b : ℂ) : 2 * (b.re:ℂ) = b + conj b := by
    apply Complex.ext <;> simp [two_mul]
  have eq : 2 * (moment f j + ∑ x ∈ range s, ((w x).re:ℂ) * (ζ^x)^j) =
      (moment f j + ∑ x ∈ range s, w x * (ζ^x)^j) +
      (moment f j + ∑ x ∈ range s, conj (w x) * (ζ^x)^j) := by
    rw [mul_add,two_mul,mul_sum]
    simp only [← mul_assoc,e,add_mul,sum_add_distrib]
    ac_rfl
  have b := (norm_add_le _ _).trans (add_le_add h₁ h₃)
  change ‖(moment f j + ∑ x ∈ range s, w x * (ζ^x)^j) +
      (moment f j + ∑ x ∈ range s, conj (w x) * (ζ^x)^j)‖ ≤ δ + δ at b
  rw [← eq,norm_mul,Complex.norm_ofNat] at b
  change ‖moment f j + ∑ x ∈ range s, ((w x).re:ℂ) * (ζ^x)^j‖ ≤ δ
  linarith

end Growth.FourierPad
end
