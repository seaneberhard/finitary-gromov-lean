/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnBad

/-! Rescale the padded probe estimate, preserving the cost of a linear record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


variable {t d : ℕ}

theorem probe_large (big : 120000000 ≤ t) : 6000001 ≤ t^20 :=
  (by omega : 6000001 ≤ t).trans (Nat.le_self_pow (by decide) _)

theorem probe_power (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    d ≤ (t^20)^3000001 := by
  rw [← pow_mul]
  exact dim.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem probe_fee (big : 120000000 ≤ t) (fee : n ≤ t^27187000) (d : ℕ) :
    ((t^20)^9+3)*(n*d) ≤ d*t^27187899 := by
  have h : 3 ≤ t^180 := (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have c : (t^20)^9+3 ≤ t^181 := by
    rw [← pow_mul,show (20:ℕ)*9=180 by decide,pow_succ' t 180]
    exact (Nat.add_le_add_left h _).trans ((two_mul _).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega)))
  rw [mul_comm n,mul_left_comm _ d]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul c fee).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem probe_margin (big : 120000000 ≤ t) :
    14*(tower t 22830000)⁻¹ ≤ (tower (t^20) 758433)⁻¹ ∧
    (tower (t^20) 758433)⁻¹ ≤ (tower (t^20) 9)⁻¹ := by
  refine ⟨?_,inv_anti₀ (tower_pos _ _) (tower_mono (probe_large big) (by decide))⟩
  have b : 6000001 ≤ t := by omega
  have h : tower (t^20) 758433 = tower t 15168660 := by rw [tower,tower,← pow_mul]
  rw [h,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_right ((by norm_num : (14:ℝ) ≤ 80000).trans
    (tower_big b 15168660 (by decide))) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise b (by decide) (by omega)

end Front
end BGT.Gap.Power.Rotations
