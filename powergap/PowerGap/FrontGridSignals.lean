/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSpreadRemaining
public import PowerGap.DiscReturnRadius

/-! The nonnegative harmonic mass on the truncated radial grid. -/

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


structure WaveGrid (N m h k : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < k
  le : k ≤ m
  low : 0 ≤ ρ
  high : ρ ≤ 1
  mid : 1/2 ≤ ρ^k
  quiet : Disc.Quiet N m h ρ (45*N)

def radial (N : ℕ) (ρ : ℝ) (i : ℕ) : ℂ := ρ*phase N i

def wave (N m : ℕ) (ρ : ℝ) (Y : Rot E) (i : ℕ) : ℝ :=
  1+(signal m Y (radial N ρ i)).re

theorem WaveGrid.size (s : WaveGrid N m h k ρ) : 0 < N := by
  have := s.quiet.extra
  omega

theorem WaveGrid.unit (s : WaveGrid N m h k ρ) (i : ℕ) : ‖radial N ρ i‖ = ρ := by
  rw [radial,norm_mul,phase_norm s.size,mul_one,Complex.norm_real,Real.norm_of_nonneg s.low]

omit [FiniteDimensional ℝ E] in
theorem WaveGrid.total (s : WaveGrid N m h k ρ) (Y : Rot E) :
    ∑ i ∈ range N, wave N m ρ Y i = N := by
  have r := s.quiet.extra
  have l := congrArg Complex.re (return_cancel (h := 0) Y ρ (by simpa using
    (show m < N by omega) : (0+1)*m < N))
  simp only [pow_zero,mul_one,Complex.re_sum,Complex.zero_re] at l
  simp only [wave,radial,sum_add_distrib,l,sum_const,card_range,nsmul_eq_mul,mul_one,add_zero]

theorem signal_short (Y : Rot E) (m : ℕ) (a : ‖z‖ ≤ 1) : ‖signal m Y z‖ ≤ m := by
  have f := signal_trim Y (Nat.zero_le m) a
  simpa [signal_form] using f

theorem wave_bounds [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E) (i : ℕ) :
    0 ≤ wave N m ρ Y i ∧ wave N m ρ Y i ≤ 2*m := by
  let z := radial N ρ i
  have r := s.quiet.extra
  have a : ‖z‖ ≤ 1 := (s.unit i).le.trans s.high
  have u : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [show ‖z‖ = ρ from s.unit i]; exact s.quiet.half
  have e := jump_near Y s.quiet.pos a u
  rw [show ‖z‖ = ρ from s.unit i] at e
  have b : ‖signal m Y z‖ ≤ m := signal_short _ _ a
  have n : (m:ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have p : (1:ℝ) ≤ m := by exact_mod_cast s.quiet.pos
  have l := real_half (b.trans (by linarith only [p,n] : (m:ℝ) ≤ 45*N))
    (mul_nonneg (by positivity) (pow_nonneg s.low _)) s.quiet.tiny
    (jump_unit Y s.quiet.pos u) e
  change 0 ≤ 1+(signal m Y z).re ∧ 1+(signal m Y z).re ≤ 2*m
  exact ⟨by linarith only [l], by linarith only [p,(Complex.re_le_norm _).trans b]⟩

end Front
end BGT.Gap.Power.Rotations
