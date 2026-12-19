/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairMove

/-! Budget for induction on the tensor order. The amplification of the displacement and the final approximation error use separate scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

variable {t i h q n m : ℕ} {ε : ℝ}

def tensorLoss (t q : ℕ) := (tower t 5)^q*(tower t 109070)⁻¹

theorem tensor_min (t q : ℕ) : (tower t 109070)⁻¹ ≤ tensorLoss t q :=
  le_mul_of_one_le_left (inv_nonneg.mpr (tower_pos _ _).le) (one_le_pow₀ (tower_one _ _))

theorem tensor_pos (t q : ℕ) : 0 < tensorLoss t q :=
  (inv_pos.mpr (tower_pos _ _)).trans_le (tensor_min _ _)

theorem moment_spend (big : 600001 ≤ t) (dim : n ≤ t^108960)
    (parts : (m:ℝ) ≤ power t 108970) (q : ℕ) :
    n*(2*(4*(tower t 109070)⁻¹) + m*(6*tensorLoss t q)) ≤ tensorLoss t (q+1) := by
  have b : 1 ≤ tower t 4 := tower_one _ _
  have w : 14 ≤ tower t 4 := (by norm_num : (14:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
  have dn : (n:ℝ) ≤ tower t 4 :=
    strong_dim big (dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) _ (by decide)
  have dm : (m:ℝ) ≤ tower t 4 := parts.trans (polynomial_le_tower big (by decide) _ (by decide))
  have k : (n:ℝ)*(8+6*m) ≤ tower t 5 := by
    have f : 8+6*(m:ℝ) ≤ (tower t 4)^2 := by
      nlinarith only [dm,b,w]
    exact (mul_le_mul dn f (by positivity) (tower_pos _ _).le).trans
      ((pow_succ' _ 2).symm.le.trans (tower_raise big (by decide) (by omega)))
  have v : tensorLoss t (q+1) = tower t 5*tensorLoss t q := by
    simp only [tensorLoss,pow_succ',mul_assoc]
  rw [v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k (tensor_pos _ _).le)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tensor_min t q)
      (by norm_num : (0:ℝ) ≤ 4)) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) (Nat.cast_nonneg n))
  exact le_of_eq (by ring)

theorem tensor_power (big : 600001 ≤ t) {a b c : ℕ}
    (dim : q ≤ t^b) (le : a+b ≤ c) : (tower t a)^q ≤ tower t c := by
  refine (pow_le_pow_right₀ (tower_one _ _) dim).trans ?_
  unfold tower
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) le)

theorem moment_exact (big : 600001 ≤ t) (dim : q ≤ t^108960) :
    tensorLoss t q ≤ (tower t 109040)⁻¹ := by
  have f := tensor_power (a := 5) (c := 109040) big dim (by decide)
  rw [tensorLoss,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
    one_mul]
  exact (mul_le_mul_of_nonneg_right f (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem moment_ready (big : 600001 ≤ t) (dim : q ≤ t^108960)
    (p : 0 ≤ ε) (use : ε ≤ scalarTrack t i h / tower t 218100) :
    (tower t 109076)^q*ε ≤ scalarTrack t i h*tower t 109189 := by
  have k := tensor_power (a := 109076) (c := 218100) big dim (by decide)
  have l := (stage_δ big i).le.trans (track_base big i h)
  have u := (le_div_iff₀ (tower_pos _ _)).mp use
  rw [mul_comm] at u
  exact (mul_le_mul_of_nonneg_right k p).trans (u.trans (le_mul_of_one_le_right l (tower_one _ _)))

end Sketch
end BGT.Gap.Power.Rotations
