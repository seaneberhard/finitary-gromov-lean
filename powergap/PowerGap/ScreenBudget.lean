/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenRead
public import PowerGap.ShieldedJoint

/-! The deterministic loss is linear in the number of moments and in the relative exceptional rank. -/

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
set_option exponentiation.threshold 1200000

variable {U : Rot E} {m L : ℕ}

omit [FiniteDimensional ℝ E] in
theorem screen_budget (big : 600001 ≤ t) (rk : t^235198 ≤ finrank ℝ E)
    (q : finrank ℝ Q ≤ t^153000) :
    let f := 4*dR Q*(dR E)⁻¹
    0 ≤ f ∧ (↑(t^(powerLength t (finrank ℝ E)):ℕ):ℝ)*f ≤ 1 ∧
      (power t 2)⁻¹ + 96*((↑(t^(powerLength t (finrank ℝ E)):ℕ):ℝ)*f) ≤ (power t 1)⁻¹ := by
  intro f
  have b : power t 235198 ≤ dR E := by unfold power dR; exact_mod_cast rk
  have c : dR Q ≤ power t 153000 := by unfold power dR; exact_mod_cast q
  have dp := (power_pos big _).trans_le b
  have rp := dR_nonneg Q
  have u : power t (powerLength t (finrank ℝ E))*f ≤ (power t 2)⁻¹ := by
    unfold f
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ dp (power_pos big _),one_mul,mul_left_comm _ (4:ℝ),mul_assoc]
    apply le_trans _ (spread_cost big rk)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left c (power_pos big _).le) (power_pos big _).le)
        (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [power_mul,power_mul,mul_assoc (4000:ℝ),power_mul]
    exact mul_le_mul (by norm_num) (power_mono big (by omega)) (power_pos big _).le (by norm_num)
  refine ⟨by unfold f; positivity,u.trans (inv_le_one_of_one_le₀ (power_one big _)),?_⟩
  have z : 97*(power t 2)⁻¹ ≤ (power t 1)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
    exact power_gain big (by decide) (by norm_num)
  change _ + 96*(power t (powerLength t (finrank ℝ E))*f) ≤ _
  linarith only [u,z]

end Sketch
end BGT.Gap.Power.Rotations
