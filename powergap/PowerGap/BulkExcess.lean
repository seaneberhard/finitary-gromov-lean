/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkGrid

/-! An estimate for the positive part of the real trace. The return term cancels when summed around the circle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def excess (z : ℂ) : ℝ := max (z.re-1) 0

theorem excess_nonneg (z : ℂ) : 0 ≤ excess z := le_max_right _ _

theorem point_charge (s : 0 ≤ ε) (floor : -1 ≤ z.re)
    (diff : ‖z-z*w^h‖ ≤ 2*(h:ℝ))
    (small : ε ≤ 1 → ‖z‖ ≤ 1/36 ∧ ‖w‖ ≤ 1/2) :
    excess z ≤ (z*w^h).re + (1/2:ℝ)^h + (2*h+2)*ε := by
  rcases le_or_gt ε 1 with a|a
  · obtain ⟨b,c⟩ := small a
    have f : z.re - 1 ≤ 0 := by linarith only [(Complex.re_le_norm _).trans b]
    rw [excess,max_eq_right f]
    have x : ‖z*w^h‖ ≤ (1/2:ℝ)^h := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (by linarith only [b] : ‖z‖ ≤ 1)).trans
        (pow_le_pow_left₀ (norm_nonneg _) c _)
    exact add_nonneg (by linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans x)).1]) (by positivity)
  have x := (Complex.re_le_norm _).trans diff
  rw [Complex.sub_re] at x
  have y := le_mul_of_one_le_right (show 0 ≤ 2*(h:ℝ)+2 by positivity) a.le
  have p : 0 ≤ (1/2:ℝ)^h := by positivity
  exact max_le (by linarith only [x,y,p]) (by linarith only [floor,x,y,p])

theorem sum_charge {Z W : ℕ → ℂ} {A : ℕ → ℝ} {B : ℝ}
    (p : ∀ k ∈ range N, excess (Z k) ≤ (Z k * W k ^ h).re + (1/2:ℝ)^h + (2*h+2)*A k)
    (silent : ∑ k ∈ range N, Z k * W k^h = 0)
    (bound : ∑ k ∈ range N, A k ≤ B) :
    ∑ k ∈ range N, excess (Z k) ≤ N*(1/2:ℝ)^h + (2*h+2)*B := by
  refine (sum_le_sum p).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← Complex.re_sum,silent,Complex.zero_re,
    zero_add,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (by positivity))

end BGT.Gap.Power.Rotations.Sketch.Bulk
