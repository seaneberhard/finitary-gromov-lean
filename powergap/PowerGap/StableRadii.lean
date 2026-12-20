/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseMargins

/-! Fixed coarse and fine resolutions through all net comparisons. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


def fixedR (t : ℕ) := resolution t (t^32)
def fixedS (t : ℕ) := intermediate t (t^32)
def fixedFine (t : ℕ) := resolution t (t^32+1)

theorem fixed_floor (big : 6000001 ≤ t) (j : ℕ) (a : j ≤ t^32+1) :
    (tower t 39)⁻¹ ≤ resolution t j := by
  have p : 1 ≤ t^32 := one_le_pow₀ (by omega)
  have k : 2*j+1 ≤ t^33 := by
    rw [pow_succ' t 32]
    exact le_trans (by omega : 2*j+1 ≤ 5*t^32) (Nat.mul_le_mul_right _ (by omega))
  exact (inv_le_inv₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _)).mpr
    (tensor_power big k (by decide))

theorem fixed_upper (t : ℕ) : fixedR t ≤ (tower t 36)⁻¹ := by
  rw [fixedR,resolution,dyadic]
  apply inv_anti₀ (tower_pos _ _)
  unfold tower
  rw [← pow_mul,show 36 = 4+32 by decide,pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

theorem fixed_width (big : 6000001 ≤ t) :
    (tower t 1164660)⁻¹ ≤ fixedFine t :=
  (inv_anti₀ (tower_pos _ _) (tower_mono big (by decide : 39 ≤ 1164660))).trans
    (fixed_floor big _ le_rfl)

theorem fixed_columns (big : 6000001 ≤ t) (p : 0 ≤ x) (dim : x ≤ power t 3000001) :
    √x*(2*fixedR t) ≤ (tower t 25)⁻¹ ∧
      4*x*(tower t 4)⁻¹ ≤ 1 ∧ √x*fixedR t ≤ (tower t 4)⁻¹ := by
  obtain ⟨a,b⟩ := dimension_small big p dim
  have v : √x*(2*fixedR t) ≤ (tower t 25)⁻¹ := by
    rw [mul_left_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (fixed_upper t) (by positivity)).trans
      (tower_fraction big (by decide) (by decide) b)
  refine ⟨v,?_,?_⟩
  · rwa [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul]
  refine le_trans ?_ (v.trans (inv_anti₀ (tower_pos _ _) (tower_mono big (by decide))))
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (dyadic_pos _ _).le
    (by norm_num : (1:ℝ) ≤ 2)) (sqrt_nonneg _)

theorem fixed_pairs (big : 6000001 ≤ t) (b : y ≤ (tower t 25)⁻¹) :
    y ≤ 1/4 ∧ (tower t 12)^5*y ≤ ((tower t 4)⁻¹)^4 := by
  refine ⟨b.trans ?_,(mul_le_mul_of_nonneg_left b (pow_nonneg (tower_pos _ _).le _)).trans ?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (tower_up big _ (by decide) (by norm_num))
  exact tower_margin big (tower_raise big (by decide : 12 < 13) (by omega)) (by decide)
    (by decide) (by omega)

theorem fixed_record (big : 6000001 ≤ t) (p : 0 ≤ x) (dim : x ≤ power t 3000001) :
    1+(tower t 51)⁻¹ ≤ 2^(t^52)*(tower t 51)⁻¹ ∧
      4*x*(tower t 51)⁻¹ ≤ fixedFine t := by
  constructor
  · have a : (tower t 51)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)
    apply le_trans (by linarith only [a] : 1+(tower t 51)⁻¹ ≤ 2)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact tower_times big (tower_up big 3 (by decide) (by norm_num))
      (le_refl (tower t 51)) (by decide : 3 < 52) (by decide) (tower_pos _ _).le
  exact (tower_fraction big (b := 39) (by decide) (by decide) (dimension_small big p dim).1).trans
    (fixed_floor big _ le_rfl)

end Sketch
end BGT.Gap.Power.Rotations
