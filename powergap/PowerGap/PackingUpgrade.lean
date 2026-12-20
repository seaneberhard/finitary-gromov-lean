/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PackingIteration

/-! Use the explicit smaller cover at some product length to deduce the original rotation bound with the full quadratic allowance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

theorem power_precision {t h : ℕ} (big : 4 ≤ t) :
    ((↑(2^(t^h) : ℕ):ℝ)^100)⁻¹ ≤ 1/4000 := by
  have p : 0 < t := by omega
  have e : (2:ℝ) ≤ (↑(2^(t^h):ℕ):ℝ) := by
    exact_mod_cast (Nat.le_self_pow (show t^h ≠ 0 by positivity) 2)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (4000:ℝ) ≤ 2^100) (pow_le_pow_left₀ (by norm_num) e _))

theorem upgrade {t r j l h d : ℕ} (big : 4 ≤ t) (pos : 0 < r)
    (width : 2*r+1 ≤ t) (many : j ≤ t) (room : l+j+2 ≤ h) (ord : l ≤ r)
    (endpt : d < r+j) (test : ManyScales t r d l) :
    RotationPacking (2^(t^h)) (t^d) (2^(t^(2*r))) := by
  intro E _ _ _ _ W B dim size sep cent cover
  by_contra! start
  have g : CenterCover W (2^(t^h)) B := ⟨cent,cover⟩
  have fine := power_precision (h := h) big
  obtain ⟨u,a,D,sub,z,k⟩ := g.grow fine big pos width many room ord dim sep start test le_rfl
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (a.last big endpt)).not_ge
    (k.trans ((g.limit fine (stage_fits big many room le_rfl) sub z).trans size))

end BGT.Gap.Power.Rotations
