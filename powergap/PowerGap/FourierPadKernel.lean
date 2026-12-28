/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace Growth.FourierPad

open Finset
open scoped ComplexConjugate

variable {s N i j r : ℕ} {ζ : ℂ} {D : Finset ℕ} {δ : ℝ} {f : Fin N → ℂ}

/-! Inverse Fourier coefficients on a finite cyclic grid. -/

theorem cyclic (w : ℂ) (sp : 0 < s) (h : w^s = 1) (jp : j ≤ s) :
    w^(s-j) = conj (w^j) := by
  have a := Complex.norm_eq_one_of_pow_eq_one h sp.ne'
  have b : w ≠ 0 := by
    intro z
    rw [z,norm_zero] at a
    norm_num at a
  apply mul_left_cancel₀ (pow_ne_zero j b)
  rw [← pow_add,Nat.add_sub_of_le jp,h,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,norm_pow,a]
  simp

theorem character (u : IsPrimitiveRoot ζ s) (sp : 0 < s) (hi : i < s) (hj : j < s) :
    ∑ x ∈ range s, conj ((ζ^x)^i)*(ζ^x)^j = if i=j then (s:ℂ) else 0 := by
  have c := Complex.norm_eq_one_of_pow_eq_one u.pow_eq_one sp.ne'
  by_cases h : i=j
  · rw [ite_eq_left h,← h]
    have e (x : ℕ) : conj ((ζ^x)^i)*(ζ^x)^i = 1 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,norm_pow,c]
      simp
    simp only [e,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [ite_eq_right h]
  have pow : ∀ x : ℕ, conj ((ζ^x)^i)*(ζ^x)^j = (conj (ζ^i)*ζ^j)^x := by
    intro x
    rw [mul_pow,← map_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
        mul_comm x i,mul_comm x j]
  have ne : conj (ζ^i)*ζ^j ≠ 1 := by
    intro z
    apply h
    apply u.pow_inj hi hj
    have v := congrArg (fun a : ℂ => ζ^i*a) z
    rw [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,c] at v
    simpa using v.symm
  simp only [pow]
  rw [geom_sum_eq ne s,mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm i s,mul_comm j s,
    pow_mul,pow_mul,u.pow_eq_one]
  simp

def moment (f : Fin N → ℂ) (j : ℕ) := ∑ i, f i ^ j

def baseWeight (s : ℕ) (ζ : ℂ) (D : Finset ℕ) (f : Fin N → ℂ) (x : ℕ) :=
  ((N:ℂ)-∑ j ∈ D, moment f j * conj ((ζ^x)^j))/s

theorem sum_constant (u : IsPrimitiveRoot ζ s) (sp : 0 < s) (hj : j < s) :
    ∑ x ∈ range s, (ζ^x)^j = if 0=j then (s:ℂ) else 0 := by
  simpa only [pow_zero,map_one,one_mul] using (character u sp sp hj)

end Growth.FourierPad
end
