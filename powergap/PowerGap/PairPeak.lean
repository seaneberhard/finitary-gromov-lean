/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScaledPair

/-! The pair covariance of a flat harmonic tensor is small. This argument tests one eigenvector directly and does not delete any exceptional directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 1200000
open TensorProduct Submodule
open scoped RealInnerProductSpace

variable {t i h : ℕ} {big : 600001 ≤ t}
  {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset I} {B : I → Rot E}
  {J K : E →L[ℝ] E} {D : E ⊗[ℝ] E →L[ℝ] E ⊗[ℝ] E}

theorem Ready.pair_bound (a : Ready big i h s B J K) (c : Covariance D)
    (fixed : Fixed (relatives s B) (fun U => congrIsometry U U)
      D (scalarTrack t i h*tower t 114150))
    (flat : ∀ y, ‖y‖ = 1 → ∃ v, ‖v‖ ≤ 1 ∧ PairHarmonic J K v ∧
      (finrank ℝ E:ℝ)*‖mat v‖^2 ≤ 10 ∧ ⟪D y,y⟫ = |⟪y,v⟫|^2) :
    ‖D‖ ≤ 2*(threshold t*dimensionFactor t (finrank ℝ E)) := by
  have m : finrank ℝ (E ⊗[ℝ] E) = finrank ℝ E * finrank ℝ E := finrank_tensorProduct
  have e := pair_margin big a.dim
  rw [← m] at e
  have tp : 1 ≤ t := by omega
  have h₁ := factor_lower big a.rank a.dim
  have cp := zero_lt_one.trans_le h₁
  have raised := le_mul_of_one_le_right (threshold_pos big).le h₁
  by_contra! high
  have k : 1 ≤ (↑(t^100750:ℕ):ℝ)*threshold t :=
    (mul_inv_cancel₀ (by positivity : (↑(t^100750:ℕ):ℝ) ≠ 0)).ge
  have pay := k.trans (mul_le_mul_of_nonneg_left raised (by positivity))
  obtain ⟨P,dim,f,y,hy,n,large⟩ := c.peak (mul_pos (threshold_pos big) cp) (inv_pos.mpr (tower_pos t 3))
    pay fixed (by linarith only [e,high,raised])
  have pr := pair_stability big a.dim i h
  rw [← m] at pr
  have v := a.pair_space (P := P) (fun U hu => (f _ hu).trans pr) dim y hy n.le
  obtain ⟨w,b,kill,loss,eq⟩ := flat y n
  have tail := pair_tail big a.dim
  have z := v.pair a.units n.le b kill (pair_rank big a.rank)
    (tail.trans (by linarith only [threshold_small big]))
  have small := scaled_pair_loss big a.rank a.dim loss
  have pos : 0 ≤ (finrank ℝ (E ⊗[ℝ] E):ℝ)*(tower t 3)⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.mpr (tower_pos _ _).le)
  have u : |⟪y,w⟫| ≤ rootThreshold t*√(dimensionFactor t (finrank ℝ E)) := by
    linarith only [z,small,tail,scaled_threshold_root big h₁]
  have r := pow_le_pow_left₀ (abs_nonneg _) u 2
  rw [mul_pow,rootThreshold_sq,Real.sq_sqrt cp.le] at r
  linarith only [large,r,eq,pos]

end BGT.Gap.Power.Rotations
