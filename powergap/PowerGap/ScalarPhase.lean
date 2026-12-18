/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RealPhase
public import PowerGap.ScalarDeviation

/-! Real and complex scalar actions at a unit phase. -/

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

theorem scale_product (s : ScalarList J K) (a : J = 0 → u.im = 0) (v : ℂ) :
    scaleMatrix J (u*v) = scaleMatrix J u * scaleMatrix J v := by
  rcases (scalar_cases s).1 with h|h
  · subst J
    simp [scaleMatrix,Complex.mul_re,a rfl,mul_smul]
    exact smul_comm _ _ _
  simp only [scaleMatrix,Complex.mul_re,Complex.mul_im,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,h.square]
  module

theorem scale_nat (s : ScalarList J K) (a : J = 0 → u.im = 0) (n : ℕ) :
    scaleMatrix J (u^n) = scaleMatrix J u ^ n := by
  induction n with
  | zero => simp [scaleMatrix]
  | succ n ih => rw [pow_succ',scale_product s a,ih,pow_succ']

theorem scale_unit (s : ScalarList J K) (a : J = 0 → u.im = 0) (b : ‖u‖ = 1) :
    adjoint (scaleMatrix J u)*scaleMatrix J u = 1 ∧
      scaleMatrix J u * adjoint (scaleMatrix J u) = 1 := by
  have e : (‖u‖:ℂ) ^2 = 1 := by simp [b]
  have h : conj u * u = 1 := by rw [Complex.conj_mul',e]
  have c : J = 0 → (conj u).im = 0 := by intro l; simp [a l]
  rw [scale_adj (scalar_skew (scalar_cases s).1),← scale_product s c,← scale_product s a,
    mul_comm u,h]
  simp [scaleMatrix]

omit [FiniteDimensional ℝ E] in
theorem scale_central (c : Commute J X) (u : ℂ) : Commute (scaleMatrix J u) X := by
  change _ * _ = _ * _
  rw [scaleMatrix,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,one_mul,mul_one,c.eq]

theorem scale_symmetric (s : ScalarList J K) (u : ℂ) :
    scaleMatrix J u + adjoint (scaleMatrix J u) = (2*u.re) • (1:E →L[ℝ] E) := by
  rw [scale_adj (scalar_skew (scalar_cases s).1)]
  simp only [scaleMatrix,Complex.conj_re,Complex.conj_im]
  module

end Sketch
end BGT.Gap.Power.Rotations
