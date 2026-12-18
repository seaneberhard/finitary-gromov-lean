/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PhaseLift

/-! Lifting a nearly multiplicative phase on a finite interval to a nearly additive real path. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ}

structure PhasePath (H : ℕ) (ε : ℝ) (w : ℕ → ℂ) : Prop where
  unit : ∀ j, ‖w j‖ = 1
  start : w 0 = 1
  eps : 0 ≤ ε
  tiny : ε ≤ 1/10
  mul : ∀ i j, i+j ≤ H → ‖w (i+j) - w i*w j‖ ≤ ε

def phaseError (w : ℕ → ℂ) (j : ℕ) : ℝ := (w (j+1)/(w j*w 1)).arg

def phaseSum (w : ℕ → ℂ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ((w 1).arg + phaseError w i)

theorem PhasePath.nz (p : PhasePath H ε w) (j : ℕ) : w j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [p.unit]; norm_num)

theorem PhasePath.error (p : PhasePath H ε w) (small : j+1 ≤ H) :
    |phaseError w j| ≤ 2*ε := by
  apply (unitPhase_arc (Complex.abs_arg_le_pi _)).trans
  have q : ‖w (j+1)/(w j*w 1)‖ = 1 := by simp [p.unit]
  rw [unitPhase_of_unit q,div_sub_one (mul_ne_zero (p.nz j) (p.nz 1)),
    norm_div,norm_mul,p.unit,p.unit,one_mul,div_one]
  exact mul_le_mul_of_nonneg_left (p.mul _ _ small) (by norm_num)

theorem PhasePath.lift (p : PhasePath H ε w) (j : ℕ) :
    unitPhase (phaseSum w j) = w j := by
  induction j with
  | zero => simp [phaseSum,unitPhase_zero,p.start]
  | succ j ih =>
    have e : phaseSum w (j+1) = phaseSum w j + ((w 1).arg+phaseError w j) :=
      sum_range_succ _ _
    have q : ‖w (j+1)/(w j*w 1)‖ = 1 := by simp [p.unit]
    rw [e,unitPhase_add,ih,unitPhase_add,phaseError,unitPhase_of_unit q,
      unitPhase_of_unit (p.unit 1),← mul_assoc,mul_div_cancel₀ _ (mul_ne_zero (p.nz j) (p.nz 1))]

theorem PhasePath.approx_add (p : PhasePath H ε w) (small : j+k ≤ H) :
    |phaseSum w (j+k)-(phaseSum w j+phaseSum w k)| ≤ 2*ε := by
  induction k with
  | zero => simp [phaseSum,p.eps]
  | succ k ih =>
    have s := ih (by omega)
    have u := p.error (j := j+k) (by omega)
    have v := p.error (j := k) (by omega)
    have e (i : ℕ) : phaseSum w (i+1) = phaseSum w i + ((w 1).arg+phaseError w i) :=
      sum_range_succ _ _
    have r : |phaseSum w (j+(k+1))-(phaseSum w j+phaseSum w (k+1))| ≤ π := by
      rw [← Nat.add_assoc,e,e k]
      rw [abs_le] at s u v ⊢
      constructor <;> linarith only [s,u,v,p.tiny,Real.two_le_pi]
    apply (unitPhase_arc r).trans
    rw [unitPhase_sub,unitPhase_add,p.lift,p.lift,p.lift,
      div_sub_one (mul_ne_zero (p.nz _) (p.nz _)),norm_div,norm_mul,
      p.unit,p.unit,one_mul,div_one]
    exact mul_le_mul_of_nonneg_left (p.mul _ _ small) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
