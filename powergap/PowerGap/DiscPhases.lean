/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AsymmetricMoment
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Finite Parseval quadrature will be used both for screened trace errors and for the real trace of the product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def root (N : ℕ) := Complex.exp (2*Real.pi*Complex.I/N)
def phase (N k : ℕ) := root N ^ k

theorem primitive (p : 0 < N) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N p.ne'

theorem phase_norm (p : 0 < N) (k : ℕ) : ‖phase N k‖ = 1 := by
  rw [phase,norm_pow,(primitive p).norm'_eq_one p.ne',one_pow]

theorem multiply_conj (x : ℂ) : x*conj x = (↑(‖x‖^2:ℝ):ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem unit_square (u : ‖z‖ = 1) : z*conj z = 1 := by
  rw [multiply_conj,u,one_pow,Complex.ofReal_one]

theorem phase_sum (hi : i < N) (hj : j < N) :
    ∑ k ∈ range N, phase N k^i * conj (phase N k^j) = if i=j then (N:ℂ) else 0 := by
  have p : 0 < N := by omega
  by_cases e : i=j
  · subst j
    have same (k : ℕ) : phase N k ^ i * conj (phase N k ^ i) = 1 :=
      unit_square (by rw [norm_pow,phase_norm p,one_pow])
    simp only [same,sum_const,card_range,nsmul_eq_mul,mul_one,ite_true]
  let x := root N ^ i * conj (root N ^ j)
  have unit : x ^ N = 1 := by
    unfold x
    rw [mul_pow,← map_pow,pow_right_comm,pow_right_comm _ j N,
      (primitive p).pow_eq_one,one_pow,one_pow,map_one,mul_one]
  have off : x ≠ 1 := by
    intro he
    have y : root N^i = root N^j := by
      have z := congrArg (fun a => a*root N^j) he
      change root N^i * conj (root N^j) * root N^j = 1*root N^j at z
      rw [mul_assoc,mul_comm (conj _),unit_square (show ‖root N ^ j‖ = 1 from phase_norm p j),mul_one,one_mul] at z
      exact z
    exact e ((primitive p).pow_inj hi hj y)
  rw [ite_eq_right e]
  have r (k : ℕ) : phase N k^i * conj (phase N k^j) = x^k := by
    rw [phase,pow_right_comm,pow_right_comm _ k j]
    simp only [x,mul_pow,map_pow]
  simp_rw [r]
  exact (mul_eq_zero.mp ((geom_sum_mul x N).trans (by rw [unit,sub_self]))).resolve_right
    (sub_ne_zero.mpr off)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
