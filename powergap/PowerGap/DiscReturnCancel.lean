/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnPhases

/-! Cancellation of the nonlinear remainder and conversion from real parts to moduli. -/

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


theorem silent.zero {F : ℂ → ℂ} (h : silent N n ρ F) (p : n < N) :
    ∑ i ∈ range N, F (ρ*phase N i) = 0 := by
  simpa using h 0 (by omega)

omit [FiniteDimensional ℝ E] in
theorem signal_silent (V : Rot E) (N M : ℕ) (ρ : ℝ) :
    silent N M ρ (signal M V) := by
  rw [show signal M V = fun z => ∑ i ∈ range M, (coeff V i:ℂ)*z^(i+1) from funext (signal_form V M)]
  exact silence _ _ _ _

omit [FiniteDimensional ℝ E] in
theorem return_cancel (V : Rot E) (ρ : ℝ) (room : (h+1)*m < N) :
    ∑ i ∈ range N, signal m V (ρ*phase N i) * (jump m V (ρ*phase N i))^h = 0 := by
  have a (j : ℕ) : silent N ((j+1)*m) ρ (fun z => signal m V z * (jump m V z)^j) := by
    induction j with
    | zero => simpa using signal_silent V N m ρ
    | succ j ih =>
      rw [Nat.succ_mul]
      simp only [pow_succ,←mul_assoc]
      exact ih.right (fun i => (visit V i:ℂ)) m
  exact (a h).zero room

theorem twice_real (z : ℂ) : ‖z‖^2+(z*z).re = 2*z.re^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  ring

omit [FiniteDimensional ℝ E] in
theorem real_sum (V : Rot E) (ρ : ℝ) (room : m+m < N) :
    ∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2 =
    2 * ∑ i ∈ range N, (signal m V (ρ*phase N i)).re^2 := by
  have a := ((signal_silent V N m ρ).right (fun i => (coeff V i:ℂ)) m).zero room
  simp_rw [← signal_form] at a
  have b := congrArg Complex.re a
  rw [Complex.re_sum,Complex.zero_re] at b
  rw [← add_zero (∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2),← b,
    ← sum_add_distrib,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => twice_real _
end Disc

end Sketch
end BGT.Gap.Power.Rotations
