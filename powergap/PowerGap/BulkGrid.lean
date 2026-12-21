/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Integration of individual Fourier modes on a finite grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

structure Grid (N : ℕ) (g : ℕ → ℂ) : Prop where
  unit : ∀ i, ‖g i‖ = 1
  zero : ∀ k, 0 < k → k < N → ∑ i ∈ range N, g i ^ k = 0
  pair : ∀ i j, i < N → j < N →
    ∑ k ∈ range N, g k^i * conj (g k^j) = if i = j then (N:ℂ) else 0

variable {g : ℕ → ℂ}

theorem twice_re (u v : ℂ) :
    2*u.re*v.re = (u*v).re + (u*conj v).re := by
  rw [Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem Grid.mono_zero (a : Grid N g) (hi : i+1 < N) (c : ℂ) :
    ∑ k ∈ range N, (c*g k)^(i+1) = 0 := by
  simp_rw [mul_pow]
  rw [← mul_sum, a.zero _ (by omega) (by omega),mul_zero]

theorem Grid.cross (a : Grid N g) (r : i+1+j+1 < N) (c : ℂ) :
    ∑ k ∈ range N, 2*((c*g k)^(i+1)).re*((c*g k)^(j+1)).re =
        if i = j then (N:ℝ)*(‖c‖^(i+1))^2 else 0 := by
  have eq (k : ℕ) : (c*g k)^(i+1)*conj ((c*g k)^(j+1)) =
      (c^(i+1)*conj (c^(j+1)))*(g k^(i+1)*conj (g k^(j+1))) := by
    rw [mul_pow,mul_pow,map_mul]; ring
  simp_rw [twice_re,eq,← pow_add,← Nat.add_assoc]
  rw [sum_add_distrib,← Complex.re_sum,← Complex.re_sum,
    Grid.mono_zero a (i := i+1+j) (by omega),← mul_sum,
    a.pair _ _ (by omega) (by omega)]
  by_cases h : i = j
  · subst j
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow]
    simp only [ite_true,Complex.zero_re,zero_add,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,mul_comm]
  simp [h]

end BGT.Gap.Power.Rotations.Sketch.Bulk
