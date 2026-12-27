/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWaveEnergy

/-! A band with concentrated powers must put mass at the peaks of the ambient wave. -/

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
theorem wave_focus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (s : WaveGrid N m h k ρ) (Y : Rot E) (V : Rot F)
    (big : (k:ℝ) ≤ 8*∑ i ∈ range k, tau (op (V^i))^2)
    (good : ∀ i ∈ range N, wave N m ρ Y i ≤ 2 → 128*wave N m ρ V i ≤ k) :
    (N:ℝ)*k ≤ 256*m*∑ i ∈ peaks N m ρ Y, wave N m ρ V i := by
  have a (i : ℕ) (hi : i ∈ range N) :
      128*wave N m ρ V i ^ 2 ≤ k*wave N m ρ V i+
        256*m*(if 2 < wave N m ρ Y i then wave N m ρ V i else 0) := by
    obtain ⟨p,q⟩ := wave_bounds s V i
    split
    · linarith only [mul_le_mul_of_nonneg_right q p,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p]
    · rename_i u
      linarith only [mul_le_mul_of_nonneg_right (good i hi (le_of_not_gt u)) p]
  have l := sum_le_sum a
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,s.total V] at l
  rw [peaks,sum_filter]
  linarith only [l,s.large V big]

end Front
end BGT.Gap.Power.Rotations
