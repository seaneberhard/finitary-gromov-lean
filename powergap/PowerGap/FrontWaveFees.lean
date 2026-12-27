/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWaveStep

/-! Linear mass bound on the directions of high density. -/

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


def peaks (N m : ℕ) (ρ : ℝ) (Y : Rot E) :=
  (range N).filter (fun i => 2 < wave N m ρ Y i)

theorem WaveGrid.fees [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40)) :
    ∑ i ∈ peaks N m ρ Y, wave N m ρ Y i ≤ (2*h+2)*c+N*(1/2)^h := by
  have a (i : ℕ) (hi : i ∈ range N) := wave_cost s Y i (g i hi).1 (g i hi).2
  have y := sum_le_sum a
  have j := congrArg Complex.re (return_cancel Y ρ s.quiet.room)
  rw [Complex.re_sum,Complex.zero_re] at j
  simp only [radial] at y
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,j,zero_add] at y
  rw [peaks,sum_filter]
  exact y.trans (add_le_add_left (mul_le_mul_of_nonneg_left fee (by positivity)) _)

end Front
end BGT.Gap.Power.Rotations
