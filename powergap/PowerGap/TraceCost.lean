/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RawFit

/-! Error budgets for the population covariance and for its approximation by the signed lists. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t d r : ℕ}

theorem trace_cost (big : 6000001 ≤ t) (dim : d ≤ t^3000001) (rank : r < 2*t^(splitSize t d)) :
    (800:ℝ)*r + 2*d*((d:ℝ)*(tower t 4)⁻¹)^2 ≤ power t ((splitSize t d)+50) := by
  have q : (d:ℝ)^3 ≤ tower t 4 := by
    have p := Nat.pow_le_pow_left dim 3
    rw [← pow_mul] at p
    exact (show (d:ℝ)^3 ≤ power t (3000001*3) by
      unfold power; exact_mod_cast p).trans (polynomial_le_tower big (by decide) _ (by decide))
  have g := tower_pos t 4
  have b : (d:ℝ)*((d:ℝ)*(tower t 4)⁻¹)^2 ≤ 1 := by
    rw [mul_pow,← mul_assoc,← pow_succ',inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    exact q.trans (le_self_pow₀ (tower_one _ _) (by decide))
  have a : (r:ℝ) ≤ 2*power t (splitSize t d) := by unfold power; exact_mod_cast rank.le
  linarith only [a,b,power_one big (splitSize t d),
    power_gain big (by omega : (splitSize t d) < ((splitSize t d)+50)) (by norm_num : (1602:ℝ) ≤ 6000001)]

theorem sample_scale (big : 6000001 ≤ t) (x : ℝ) :
    (x * power t 3000001 * (power t 3000518)⁻¹) * power t 517 = x := by
  rw [mul_assoc x,← div_eq_mul_inv, mul_assoc,div_mul_eq_mul_div,power_mul,
    div_self (power_pos big 3000518).ne',mul_one]

theorem combined_scale (big : 6000001 ≤ t) {x y : ℝ} {u : ℕ}
    (rank : power t (u+570) ≤ x) (fit : y*power t 517 ≤ x) :
    (2*power t (u+50) + 2*y)*power t 516 ≤ x := by
  have a := (power_gain big (by omega : (u+50)+516 < (u+570))
    (by norm_num : (4:ℝ) ≤ 6000001)).trans rank
  rw [← power_mul] at a
  have b := power_gain big (by decide : 516 < 517)
    (by norm_num : (4:ℝ) ≤ 6000001)
  by_cases h : 0 ≤ y
  · linarith only [a,fit,mul_le_mul_of_nonneg_left b h]
  linarith only [a,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (power_pos big 516).le,
    (power_pos big _).le.trans rank]

open ContinuousLinearMap TensorProduct
variable {X L E : Type} [Finite L] [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E} {i h : ℕ} {big : 6000001 ≤ t}
  {v : X → E} {Y : E ⊗[ℝ] E}

def defect (Y : E ⊗[ℝ] E) : E →L[ℝ] E := 1-(finrank ℝ E : ℝ) • mat Y

theorem defect_fit (a : Ready big i h s U J K) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 1164960)) :
    ‖vec (defect (raw v))‖^2 ≤ power t ((splitSize t (finrank ℝ E))+50) := by
  obtain ⟨θ,P,u,r,m⟩ := scalar_cut a (raw_symm v) (fixed.comm norm.le)
  refine (scale_close (Nat.cast_nonneg _) P ?_ flat u m).trans (trace_cost big a.dim r)
  rw [vec_smul,vec_mat]
  erw [real_inner_smul_right _ (raw v),raw_trace,norm,mul_one]

theorem sampled_fit (a : Ready big i h s U J K) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 1164960))
    (near : ‖Y-raw v‖^2 ≤
      (power t 3000518)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E)) :
    ‖vec (defect Y)‖^2 * power t 516 ≤ (finrank ℝ E:ℝ) := by
  let d : ℝ := finrank ℝ E
  have dp : 0 ≤ d := Nat.cast_nonneg _
  have e : vec (defect Y) = vec (defect (raw v)) + d • (raw v-Y) := by
    simp only [defect,vec_sub,vec_smul,vec_mat,d,smul_sub]
    abel
  have h : power t ((splitSize t (finrank ℝ E))+570) ≤ (finrank ℝ E : ℝ) :=
    Nat.cast_le.mpr (split_power big a.rank (by omega))
  have b : ‖d • (raw v-Y)‖^2 * power t 517 ≤ d := by
    rw [norm_smul,Real.norm_of_nonneg dp,mul_pow,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (scale_cancel ((power_pos big _).trans_le h) near)
      (power_pos big _).le).trans_eq (sample_scale big d)
  rw [e]
  exact (mul_le_mul_of_nonneg_right ((norm_pair_sq _ _).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (defect_fit a norm flat fixed) (by norm_num : (0:ℝ) ≤ 2)) _))
    (power_pos big _).le).trans (combined_scale big h b)

end Sketch
end BGT.Gap.Power.Rotations
