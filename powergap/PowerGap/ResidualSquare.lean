/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewExpect

/-! Complete a square before bounding the Casimir error. This makes the exceptional rank enter quadratically after division by the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {law : Law E}

theorem square_comparison {f g : Rot E → ℝ} {c η : ℝ}
    (u : ∀ U, |g U-f U| ≤ η) (a : |law.mean (fun U => f U*g U)| ≤ c) :
    law.mean (fun U => (f U)^2) ≤ 2*c + η^2 := by
  have h : law.mean (fun U => (f U)^2) ≤
      law.mean (fun U => f U*g U) + law.mean (fun U => f U*g U) + law.mean (fun _ => η^2) := by
    unfold Law.mean
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    simp only [smul_eq_mul,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (law.pos x hx)
    have e := pow_le_pow_left₀ (abs_nonneg _) (u x.2) 2
    rw [sq_abs] at e
    nlinarith only [e,sq_nonneg (g x.2)]
  rw [law.mean_const] at h
  linarith only [h,(abs_le.mp a).2]

def squareRank (r d : ℝ) : ℝ := 4*(r+1)^2*d⁻¹

theorem squareRank_nonneg {r d : ℝ} (h : 0 ≤ d) : 0 ≤ squareRank r d := by
  unfold squareRank
  positivity

theorem square_budget {d r δ : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hδ : δ ≤ d⁻¹*d⁻¹) (k : ℕ) :
    2*(8*d * (δ + (k+1:ℝ)*(k+2)*16*d⁻¹*d⁻¹)) +
      ((k+1:ℝ)*(8*(2*(4*r*d⁻¹)+d⁻¹)))^2 ≤
        1024*(k+1:ℝ)^2*(squareRank r d+1)*d⁻¹ := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hδ le_rfl) (by positivity : (0:ℝ) ≤ 8*d)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) ?_
  unfold squareRank
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem square_rank_fit {t i j s : ℕ} {d r : ℝ} (big : 6000001 ≤ t)
    (dim : power t i ≤ d) (rk : r ≤ power t j) (rp : 0 ≤ r) (room : j+j < s+i) :
    squareRank r d ≤ power t s := by
  have p := (power_pos big _).trans_le dim
  have h : r+1 ≤ 2*power t j := by linarith only [rk,power_one big j]
  rw [squareRank,← div_eq_mul_inv,div_le_iff₀ p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left dim (power_pos big _).le)
  rw [power_mul]
  have u := power_gain big room (by norm_num : (16:ℝ) ≤ 6000001)
  rw [← power_mul] at u
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by convert u using 1; ring)

end Sketch
end BGT.Gap.Power.Rotations
