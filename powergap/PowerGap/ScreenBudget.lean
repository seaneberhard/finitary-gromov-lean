/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankLines
public import PowerGap.DiscPowers
public import PowerGap.ScreenRead
public import PowerGap.ShieldedJoint

/-! The deterministic linear loss need only be paid on a shorter prefix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem prefix_cost {d : ℕ} (big : 6000001 ≤ t) (rank : t^1512396 ≤ d) :
    4000*power t (Disc.prefixDegree (powerLength t d)+40)*power t (splitSize t d) ≤ (d:ℝ) := by
  rw [mul_assoc,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 1512396).trans_le rank
  obtain ⟨r₁,r₂⟩ := rank_lines h
  have alt := rank_alternative t d
  exact (power_gain big (by unfold Disc.prefixDegree powerLength; omega :
      Disc.prefixDegree (powerLength t d)+40+(splitSize t d) < Nat.log t d)
    (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))

omit [FiniteDimensional ℝ E] in
theorem screen_budget (big : 6000001 ≤ t) (rk : t^1512396 ≤ finrank ℝ E)
    (q : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))) :
    let f := 4*dR Q*(dR E)⁻¹
    0 ≤ f ∧ (↑(t^(Disc.prefixDegree (powerLength t (finrank ℝ E))):ℕ):ℝ)*f ≤ 1 ∧
      (power t 2)⁻¹ + 96*((↑(t^(Disc.prefixDegree (powerLength t (finrank ℝ E))):ℕ):ℝ)*f) ≤ (power t 1)⁻¹ := by
  intro f
  have b : power t 1512396 ≤ dR E := by unfold power dR; exact_mod_cast rk
  have c : dR Q ≤ power t (splitSize t (finrank ℝ E)) := by unfold power dR; exact_mod_cast q
  have dp := (power_pos big _).trans_le b
  have rp := dR_nonneg Q
  have u : power t (Disc.prefixDegree (powerLength t (finrank ℝ E)))*f ≤ (power t 2)⁻¹ := by
    unfold f
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ dp (power_pos big _),one_mul,mul_left_comm _ (4:ℝ),mul_assoc]
    apply le_trans _ (prefix_cost big rk)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left c (power_pos big _).le) (power_pos big _).le)
        (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [power_mul,power_mul,mul_assoc (4000:ℝ),power_mul]
    exact mul_le_mul (by norm_num) (power_mono big (by omega)) (power_pos big _).le (by norm_num)
  refine ⟨by unfold f; positivity,u.trans (inv_le_one_of_one_le₀ (power_one big _)),?_⟩
  have z : 97*(power t 2)⁻¹ ≤ (power t 1)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
    exact power_gain big (by decide) (by norm_num)
  change _ + 96*(power t (Disc.prefixDegree (powerLength t (finrank ℝ E)))*f) ≤ _
  linarith only [u,z]

end Sketch
end BGT.Gap.Power.Rotations
