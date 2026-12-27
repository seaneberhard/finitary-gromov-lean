/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakFee

/-! A small total radial cost excludes a large union of heavy bands. -/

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

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}


theorem low_loss {x d : ℝ} (s : ProbeSpace t) (p : 0 < N) (q : 0 < k)
    (md : m = k*t^3) (dp : 0 ≤ d) (cp : 0 ≤ c)
    (a : (t:ℝ)^10*c ≤ N) (b : (N:ℝ)*k*x ≤ 256*m*(d*c)) :
    x ≤ 1/10^24*d := by
  have h : 256*(10:ℝ)^24 ≤ t := by exact_mod_cast (le_trans (by decide) s.large : 256*10^24 ≤ t)
  have l : 256*(10:ℝ)^24*(t:ℝ)^3 ≤ (t:ℝ)^10 := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^3)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith only [h]) (by decide)
  have z := (mul_le_mul_of_nonneg_right l cp).trans a
  rw [md,Nat.cast_mul,Nat.cast_pow] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N*(k:ℝ) by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left z (show 0 ≤ (k:ℝ)*d by positivity)]

theorem WaveGrid.light [Nontrivial E] {d : ℕ} (s : ProbeSpace t)
    (w : WaveGrid N m (t^2) (t^d) ρ) (md : m = t^d*t^3) (Y : Rot E)
    (l : t^d ≤ finrank ℝ E)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c) (room : (t:ℝ)^20*c ≤ N)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N Y (ρ*phase N i)‖ ≤ 1/40)) :
    LightAt Y t d := by
  intro n _ hi
  have a : 256 ≤ t^10000 := (le_trans (by decide) s.large).trans (Nat.le_self_pow (by decide) _)
  have b : 256*dR E ≤ (↑(t^d:ℕ):ℝ)*n := by
    unfold dR
    exact_mod_cast (Nat.mul_comm 256 _ ▸ (Nat.mul_le_mul_left (finrank ℝ E) a).trans hi :
      256*finrank ℝ E ≤ t^d*n)
  have cp : 0 ≤ c := (sum_nonneg (fun i h => (g i h).1)).trans fee
  have z := grid_fees (le_trans (by decide) s.large) cp room
  exact low_loss s w.size w.pos md dR_pos.le
    (sum_nonneg fun i _ => (wave_bounds w Y i).1)
    ((mul_le_mul_of_nonneg_left (w.fees Y A fee g) (by positivity)).trans z)
    (peak_mass w Y l b)

end Front
end BGT.Gap.Power.Rotations
