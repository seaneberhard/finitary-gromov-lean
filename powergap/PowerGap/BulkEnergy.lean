/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkGrid

/-! The first two moments of a truncated geometric sum at the roots of unity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {g : ℕ → ℂ}

def lens (m : ℕ) (z : ℂ) : ℝ := 1 + (∑ j ∈ range m, z^(j+1)).re

theorem Grid.inner_sum (a : Grid N g) (l : m < N) (c : ℂ) :
    ∑ k ∈ range N, (∑ j ∈ range m, (c*g k)^(j+1)).re = 0 := by
  rw [← Complex.re_sum,sum_comm]
  rw [sum_eq_zero fun i hi => a.mono_zero (lt_of_le_of_lt (mem_range.mp hi : i+1 ≤ m) l) c, Complex.zero_re]

theorem Grid.mass (a : Grid N g) (l : m < N) (c : ℂ) :
    ∑ k ∈ range N, lens m (c*g k) = N := by
  simp only [lens, sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one, a.inner_sum l c,add_zero]

theorem Grid.inner_energy (a : Grid N g) (l : m+m < N) (c : ℂ) :
    2 * ∑ k ∈ range N, (∑ j ∈ range m, (c*g k)^(j+1)).re ^ 2 =
      (N:ℝ)*∑ i ∈ range m, (‖c‖^(i+1))^2 := by
  simp only [Complex.re_sum,sq,mul_sum,← mul_assoc,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · have h := mem_range.mp hi
    simpa only [ite_true,sq,← mul_assoc] using a.cross (i := i) (j := i) (by omega) c
  intro j hj ne
  have u := mem_range.mp hi
  have v := mem_range.mp hj
  exact (a.cross (i := j) (j := i) (by omega) c).trans (ite_eq_right ne)

theorem Grid.energy (a : Grid N g) (l : m+m < N) (c : ℂ) :
    (N:ℝ)*∑ i ∈ range m, (‖c‖^(i+1))^2 ≤
      2 * ∑ k ∈ range N, lens m (c*g k) ^ 2 := by
  have h := a.inner_energy l c
  have z := a.inner_sum (show m < N by omega) c
  have r (y : ℝ) : (1+y)^2 = 1 + 2*y + y^2 := by ring
  simp only [lens,r,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,mul_one,z]
  linarith only [h,Nat.cast_nonneg (α := ℝ) N]

theorem Grid.lower (a : Grid N g) (l : m+m < N) (j : K ≤ m)
    (u : ‖z‖ ≤ 1) (b : 1/2 ≤ ‖z‖^K) :
    (N:ℝ)*K ≤ 8 * ∑ k ∈ range N, lens m (z*g k) ^ 2 := by
  have p : ∑ _i ∈ range K, (1/2:ℝ)^2 ≤ ∑ i ∈ range m, (‖z‖^(i+1))^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono j) (fun i _ _ => sq_nonneg _))
    exact sum_le_sum fun i hi => pow_le_pow_left₀ (by norm_num)
      (b.trans (pow_le_pow_of_le_one (norm_nonneg z) u (mem_range.mp hi))) _
  rw [sum_const,card_range,nsmul_eq_mul] at p
  have r := (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) N)).trans (a.energy l z)
  linarith only [r]

theorem lens_upper (l : m < N) (u : ‖z‖ ≤ 1) : lens m z ≤ N := by
  have p : ‖∑ j ∈ range m, z^(j+1)‖ ≤ (m:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum fun j (_ : j ∈ range m) =>
      show ‖z^(j+1)‖ ≤ 1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) u)
  unfold lens
  have q : (m:ℝ)+1 ≤ N := by exact_mod_cast l
  linarith only [q,(Complex.re_le_norm _).trans p]

end BGT.Gap.Power.Rotations.Sketch.Bulk
