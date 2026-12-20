/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnWave

/-! For a complex radius the two real coefficient lists rotate together. -/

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


omit [FiniteDimensional ℝ E] in
theorem linear_energy (a b : ℝ) (x y : E) :
    ‖a • x + (-b) • y‖^2 + ‖b • x + a • y‖^2 =
      (a^2+b^2)*(‖x‖^2+‖y‖^2) := by
  simp only [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

open TensorProduct
theorem wave_combo (V : Rot E) (N : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    frame (wave V N (fun i => a*f i + b*g i)) =
      a • frame (wave V N f) + b • frame (wave V N g) := by
  have l (x : ℝ) (C : E →L[ℝ] E) : frame (x • C) = x • frame C := by
    rw [frame,vec_smul,smul_comm,← frame]
  have r (C D : E →L[ℝ] E) : frame (C + D) = frame C + frame D := by
    rw [frame,vec_add,smul_add]; rfl
  rw [← l,← l,← r,wave,wave,wave,Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
  exact congrArg frame (sum_congr rfl fun i _ => by rw [add_smul,smul_smul,smul_smul])

def waveEnergy (V : Rot E) (N : ℕ) (z : ℂ) :=
  ‖frame (wave V N (fun i => (z^i).re))‖^2 +
  ‖frame (wave V N (fun i => (z^i).im))‖^2

theorem wave_rotate (V : Rot E) (N : ℕ) (z : ℂ) :
    ‖frame (wave V N (fun i => (z^(i+1)).re))‖^2 +
    ‖frame (wave V N (fun i => (z^(i+1)).im))‖^2 = ‖z‖^2*waveEnergy V N z := by
  have r : (fun i : ℕ => (z^(i+1)).re) =
      fun i => z.re*(z^i).re + (-z.im)*(z^i).im := by
    funext i; rw [pow_succ',Complex.mul_re,neg_mul,sub_eq_add_neg]
  have j : (fun i : ℕ => (z^(i+1)).im) =
      fun i => z.im*(z^i).re + z.re*(z^i).im := by
    funext i; rw [pow_succ',Complex.mul_im,add_comm]
  rw [r,j,wave_combo,wave_combo,Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact linear_energy z.re z.im _ _
end Disc

end Sketch
end BGT.Gap.Power.Rotations
