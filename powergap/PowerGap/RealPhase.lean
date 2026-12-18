/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PhaseAverage

/-! Real unit phases have no continuous freedom. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

theorem real_unit_cases (a : ‖u‖ = 1) (b : u.im = 0) : u = 1 ∨ u = -1 := by
  have e : u = (u.re : ℂ) := by apply Complex.ext <;> simp [b]
  have f := a
  rw [e,Complex.norm_real,Real.norm_eq_abs] at f
  rcases abs_cases u.re with g|g
  · have r : u.re = 1 := by linarith
    rw [e,r,Complex.ofReal_one]
    exact Or.inl rfl
  · have r : u.re = -1 := by linarith
    rw [e,r,Complex.ofReal_neg,Complex.ofReal_one]
    exact Or.inr rfl

theorem real_unit_rigid (a : ‖u‖ = 1) (b : u.im = 0)
    (c : ‖v‖ = 1) (d : v.im = 0) (e : ‖u-v‖ ≤ 1/10) : u = v := by
  rcases real_unit_cases a b with rfl|rfl <;>
    rcases real_unit_cases c d with rfl|rfl
  · rfl
  · rw [sub_neg_eq_add,← two_mul,mul_one] at e
    norm_num at e
  · rw [norm_sub_rev,sub_neg_eq_add,← two_mul,mul_one] at e
    norm_num at e
  · rfl

theorem PhasePath.real (p : PhasePath H ε w) (r : ∀ j ≤ H, (w j).im = 0)
    (j : ℕ) (a : j ≤ H) : w j = w 1 ^ j := by
  induction j with
  | zero => simp [p.start]
  | succ j ih =>
    rw [pow_succ,← ih (by omega)]
    exact real_unit_rigid (p.unit _) (r _ a) (by simp [p.unit])
      (by simp [Complex.mul_im,r j (by omega),r 1 (by omega)]) ((p.mul _ _ a).trans p.tiny)

theorem unitPhase_real (a : u.im = 0) : (unitPhase u.arg).im = 0 := by
  by_cases nz : u = 0
  · simp [nz,unitPhase_zero]
  have h := congrArg Complex.im (unitPhase_arg u)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,a] at h
  exact (mul_eq_zero.mp h).resolve_left (norm_ne_zero_iff.mpr nz)

end Sketch
end BGT.Gap.Power.Rotations
