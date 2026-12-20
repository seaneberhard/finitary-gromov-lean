/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnEnergy

/-! The last coefficient costs less than the decrease from multiplying by the radius. -/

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


variable [Nontrivial E]

theorem wave_shift (V : Rot E) (N : ℕ) (f : ℕ → ℝ) (t : |f N| ≤ ε) :
    ‖frame (wave V N f)‖ ≤ ‖frame (wave V (N+1) f)‖ + ε := by
  have a : wave V (N+1) f - wave V N f = f N • away V N := by
    rw [wave,wave,sum_range_succ,add_sub_cancel_left]
  have b : ‖frame (wave V (N+1) f) - frame (wave V N f)‖ ≤ ε := by
    rw [← frame_sub,a,frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (away_norm V N)).trans t
  linarith only [(abs_le.mp ((abs_norm_sub_norm_le _ _).trans b)).1]

theorem wave_term {x y : ℝ} (_p : 0 ≤ y) (q : 0 ≤ x) (r : x ≤ y + ε) (s : 0 ≤ ε) :
    x^2 ≤ y^2 + ε*(x^2+1) := by
  have h : x^2 - y^2 ≤ 2*x*ε := by nlinarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_left r q]
  nlinarith only [h,mul_nonneg s (sq_nonneg (x-1))]

theorem wave_drop (V : Rot E) (pos : 0 < N) (t : 3*‖z‖^N + ‖z‖^2 ≤ 1) :
    ‖z‖^2*waveEnergy V N z ≤ waveEnergy V (N+1) z := by
  have g : 1 ≤ waveEnergy V N z := by
    unfold waveEnergy
    refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have a := split_frame (wave V (i+1) (fun j => (z^j).re))
    rw [wave_trace] at a
    simp only [pow_zero,Complex.one_re,one_pow] at a
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) a.le
  have p : 0 ≤ ‖z‖^N := by positivity
  have a (f : ℕ → ℝ) (e : |f N| ≤ ‖z‖^N) := wave_term (norm_nonneg _) (norm_nonneg _)
    (wave_shift V N f e) p
  have b := a (fun i => (z^i).re) ((Complex.abs_re_le_norm _).trans_eq (norm_pow _ _))
  have c := a (fun i => (z^i).im) ((Complex.abs_im_le_norm _).trans_eq (norm_pow _ _))
  have d := mul_le_mul_of_nonneg_right t (zero_le_one.trans g)
  have i := mul_le_mul_of_nonneg_left g p
  unfold waveEnergy at d i ⊢
  nlinarith only [b,c,d,i]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
