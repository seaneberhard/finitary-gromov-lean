/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWaveFees

/-! Plancherel lower bound including the constant coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}


omit [FiniteDimensional ℝ E] in
theorem WaveGrid.energy (s : WaveGrid N m h k ρ) (Y : Rot E) :
    2*∑ i ∈ range N, wave N m ρ Y i ^ 2 =
      2*N+(N:ℝ)*∑ i ∈ range m, (ρ^(i+1)*coeff Y i)^2 := by
  have r := s.quiet.extra
  have a := real_sum Y ρ r
  rw [trim_energy Y (by omega : m ≤ N)] at a
  have b := s.total Y
  simp only [wave,radial,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at b
  have u (x : ℝ) : (1+x)^2 = 1+2*x+x^2 := by ring
  simp only [wave,radial,u,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum]
  linarith only [a,b]

theorem WaveGrid.large (s : WaveGrid N m h k ρ) (Y : Rot E)
    (big : (k:ℝ) ≤ 8*∑ i ∈ range k, tau (op (Y^i))^2) :
    (N:ℝ)*k ≤ 64*∑ i ∈ range N, wave N m ρ Y i ^ 2 := by
  have a (i : ℕ) (hi : i ∈ range k) :
      (1/2:ℝ)^2 * coeff Y i ^ 2 ≤ (ρ^(i+1)*coeff Y i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (s.mid.trans (pow_le_pow_of_le_one s.low s.high (mem_range.mp hi))) 2) (sq_nonneg _)
  have b := (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono s.le) (fun _ _ _ => sq_nonneg _))
  rw [← mul_sum] at b
  have t : |tau (op (Y^0))| ≤ 1 := (tau_bound _).trans (norm_op _)
  have u := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,one_pow] at u
  have f := big.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_succ k)) (fun _ _ _ => sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 8))
  rw [sum_range_succ'] at f
  change (k:ℝ) ≤ 8*((∑ i ∈ range k, coeff Y i ^ 2)+tau (op (Y^0))^2) at f
  have v : (k:ℝ) ≤ 32*(2+∑ i ∈ range m, (ρ^(i+1)*coeff Y i)^2) := by
    linarith only [f,b,u]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) N),s.energy Y]

end Front
end BGT.Gap.Power.Rotations
