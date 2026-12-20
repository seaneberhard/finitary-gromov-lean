/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CaptureCost

/-! A second, scalar invariant cut fits before the next rigidity threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {t i h d : ℕ}

theorem stable_dim (big : 6000001 ≤ t) (large : t^1899996 ≤ d) :
    5*t^(splitSize t d) ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big large (by omega)))

theorem stable_fee {m n : ℕ} {b : ℝ} (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (l : 1164890 ≤ m) (u : m < n) (b₀ : 0 ≤ b) (price : b ≤ tower t m) :
    (d:ℝ)^2 * (((tower t 1164890)⁻¹)⁻¹*(b*(blockTrack t i h*tower t m))) ≤
      blockTrack t i h*tower t n := by
  let B := tower t m
  have bp : 0 < B := tower_pos _ _
  have p := (block_δ big i).le.trans (block_base big i h)
  rw [inv_inv]
  calc
    _ ≤ B^2 * (B*(B*(blockTrack t i h*B))) := by
      have w := tower_pos t 1164890
      have z := tower_pos t m
      have f := strong_dim big dim m (by omega)
      have c := tower_mono big l
      gcongr
    _ = blockTrack t i h*B^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big u (by omega)) p

theorem stable_limit (big : 6000001 ≤ t) (st : h ≤ 2) :
    blockTrack t i h*tower t 1164975 ≤ (outer big).τ i-4*blockTrack t i h := by
  let B := tower t 1165035
  let a := blockTrack t i h
  have bp : 1 ≤ B := tower_one _ _
  have p : 0 ≤ a := (block_δ big i).le.trans (block_base big i h)
  have c : 20*B^6*a ≤ (outer big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 1165035 (by decide)))
      (block_δ big i).le (block_limit big i) st).2
  rw [le_sub_iff_add_le,mul_comm,← add_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ p) c
  have r : tower t 1164975 ≤ B := tower_mono big (by decide)
  linarith only [r,bp,show B ≤ B^6 from le_self_pow₀ bp (by decide)]

theorem stable_relax (big : 6000001 ≤ t) :
    (tower t 1164870)⁻¹+(tower t 1164870)⁻¹ ≤ (tower t 1164840)⁻¹ := by
  rw [← two_mul,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have u : 2 ≤ tower t 1164840 := le_trans (by norm_num) (tower_big big _ (by decide))
  exact (mul_le_mul_of_nonneg_right u (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem stable_small (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    tower t 1164880*((d:ℝ)*(tower t 1164890)⁻¹) ≤ ((tower t 1164870)⁻¹)^2/4 := by
  let B := tower t 1164880
  have bp : 0 < B := tower_pos _ _
  have c : 4 ≤ B := le_trans (by norm_num) (tower_big big 1164880 (by decide))
  have d' : (d:ℝ) ≤ B := strong_dim big dim 1164880 (by decide)
  have a : tower t 1164870 ≤ B := tower_mono big (by decide)
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (pow_pos (tower_pos _ _) _) (by norm_num)),one_mul]
  have p := tower_pos t 1164870
  calc
    _ ≤ B*B*(B^2*B) := by gcongr
    _ = B^5 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem stable_large (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) < tower t 1164880*(((tower t 1164870)⁻¹)^2/4) := by
  let B := tower t 1164870
  have bp : 0 < B := tower_pos _ _
  have c : 4 < B := lt_of_lt_of_le (by norm_num) (tower_big big 1164870 (by decide))
  have d' : (d:ℝ) ≤ B := strong_dim big dim 1164870 (by decide)
  rw [inv_pow,← one_div,div_div,← mul_div_assoc,mul_one,
    lt_div_iff₀ (mul_pos (pow_pos bp _) (by norm_num))]
  calc
    _ ≤ B*(B^2*4) := by gcongr
    _ < B*(B^2*B) := by gcongr
    _ = B^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
