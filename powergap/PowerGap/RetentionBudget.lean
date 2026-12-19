/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnBands
public import PowerGap.TurnLaw

/-! The projection rank and scalar error fit the same bound at every step, with an allowance depending on dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Submodule ℝ E} {X Y M Z : E →L[ℝ] E} {δ ρ ε θ : ℝ}
  {V : Rot E} {A : Finset (Rot E)} {law : Law E}

set_option exponentiation.threshold 1200000

variable {L : Type} [Finite L] [DecidableEq (Rot E)] {t i h q : ℕ} {big : 600001 ≤ t}
  {s r : Finset L} {U : L → Rot E} {J K D : E →L[ℝ] E}

theorem tilt_allowance {k d w f : ℝ} (dp : 0 ≤ d) (wp : 0 ≤ w) (fp : 0 < f)
    (rank : 16*k*w^2 ≤ d) (tiny : 2*w ≤ f) :
    (8*k+2*d*(f⁻¹)^2)*w^2 ≤ d := by
  have a : 2*w*f⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one fp]; exact tiny
  have b := pow_le_pow_left₀ (show 0 ≤ 2*w*f⁻¹ by positivity) a 2
  linarith only [rank,mul_le_mul_of_nonneg_left b dp]

theorem tilt_price (a : Ready big i h s U J K) (rank : finrank ℝ Q < 2*t^199100) :
    (8*(finrank ℝ Q:ℝ)+2*finrank ℝ E*((tower t 4)⁻¹)^2)*(power t (turnError t (finrank ℝ E)))^2 ≤ finrank ℝ E := by
  apply tilt_allowance (by positivity) (power_pos big _).le (tower_pos _ _)
  · have n : (finrank ℝ Q:ℝ) ≤ 2*power t 199100 := by unfold power; exact_mod_cast rank.le
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n
      (by norm_num : (0:ℝ) ≤ 16)) (sq_nonneg (power t (turnError t (finrank ℝ E))))
    refine h.trans ?_
    rw [← mul_assoc,mul_assoc,slot_power,power_mul]
    rw [show (16:ℝ)*2=32 by norm_num]
    exact turns_fee big a.rank
  have t0 : 2*power t (turnError t (finrank ℝ E)) ≤ power t 300000 :=
    power_gain big (by have := turns_bound t (finrank ℝ E); unfold turnError; omega) (by norm_num)
  exact t0.trans (strong_dim big le_rfl 4 (by decide))

theorem auxiliary_drops (a : Ready big i h s U J K) (one : 1 ∈ relatives s U)
    (rk : finrank ℝ P * t^508 ≤ finrank ℝ E) :
    ∃ q : ℕ, (2*(q:ℝ)+1)*(scalarTrack t i h*tower t 114150) ≤ (tower t 113940)⁻¹ ∧
      Drops P ((relatives s U)^q) (power t 507) (turns t (finrank ℝ E)) := by
  obtain ⟨law,q,short,len,fix⟩ := turn_law a
  obtain ⟨θ,Q,p,r,c⟩ := coarse_scalar_cut a (tilted_symmetric law P) (fix P)
  have d := (power_pos big _).trans_le (Nat.cast_le.mpr a.rank : power t 215398 ≤ (finrank ℝ E:ℝ))
  refine ⟨q,len,drop_projection d (power_one big _) one short p c ?_ ?_ (tilt_price a r)⟩
  · rw [mul_comm 4,mul_assoc]
    have k : (finrank ℝ P:ℝ)*power t 508 ≤ finrank ℝ E := by unfold power; exact_mod_cast rk
    exact (mul_le_mul_of_nonneg_left (power_gain big (by decide) (by norm_num)) (by positivity)).trans k
  rw [slot_power]
  exact power_gain big (by unfold turnError;omega) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
