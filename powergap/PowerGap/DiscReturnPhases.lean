/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnDisc
public import PowerGap.DiscParseval

/-! Exact quadrature for products of first-return polynomials on a longer grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


def silent (N M : ℕ) (ρ : ℝ) (F : ℂ → ℂ) :=
  ∀ j : ℕ, M+j < N → ∑ i ∈ range N, ((ρ:ℂ)*phase N i)^j * F (ρ*phase N i) = 0

theorem no_alias (ρ : ℝ) (p : 0 < j) (h : j < N) :
    ∑ i ∈ range N, ((ρ:ℂ)*phase N i)^j = 0 := by
  have a : ∑ i ∈ range N, phase N i^j = 0 := by
    simpa [p.ne'] using phase_sum h (p.trans h)
  simp only [mul_pow,← mul_sum,a,mul_zero]

theorem silence (ρ : ℝ) (f : ℕ → ℂ) (M N : ℕ) :
    silent N M ρ (fun z => ∑ i ∈ range M, f i * z^(i+1)) := by
  intro j h
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have u := mem_range.mp hi
  simp_rw [mul_left_comm _ (f i),← pow_add]
  rw [← mul_sum,no_alias ρ (by omega) (by omega),mul_zero]

theorem silent.right {F : ℂ → ℂ} (h : silent N n ρ F) (f : ℕ → ℂ) (M : ℕ) :
    silent N (n+M) ρ (fun z => F z * (∑ i ∈ range M, f i * z^(i+1))) := by
  intro j g
  have a (i k : ℕ) :
      ((ρ:ℂ)*phase N k)^j * (F (ρ*phase N k) * (f i*((ρ:ℂ)*phase N k)^(i+1))) =
      f i * (((ρ:ℂ)*phase N k)^(j+(i+1))* F (ρ*phase N k)) := by
    rw [pow_add]; ring
  simp only [Finset.mul_sum,a]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have u := mem_range.mp hi
  rw [← mul_sum,h _ (by omega),mul_zero]

omit [FiniteDimensional ℝ E] in
theorem signal_form (V : Rot E) (M : ℕ) (z : ℂ) :
    signal M V z = ∑ i ∈ range M, (coeff V i:ℂ)*z^(i+1) := by
  rw [signal,realPoly,poly,mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
end Disc

end Sketch
end BGT.Gap.Power.Rotations
