/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridSignals

/-! On costly directions, subtract the oscillatory term before summing. -/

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


theorem wave_step (b : ‖w‖ ≤ 1) (e : ‖w*(1+z)-z‖ ≤ 1/4) (h : ℕ)
    (v₀ : 0 ≤ 1+z.re) (p : 0 ≤ c) (good : c ≤ 1 → ‖z‖ ≤ 1/36) :
    (if 2 < 1+z.re then 1+z.re else 0) ≤ (z*w^h).re+(2*h+2)*c+(1/2)^h := by
  rcases le_total c 1 with l|l
  · have a := good l
    have o : ¬ 2 < 1+z.re := by linarith only [(Complex.re_le_norm _).trans a]
    simp only [o,↓reduceIte]
    have m : ‖z*w^h‖ ≤ (1/2:ℝ)^h := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (a.trans (by norm_num))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (jump_small a b e) _)
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans m)).1,
      show 0 ≤ (2*(h:ℝ)+2)*c by positivity]
  have y := (Complex.re_le_norm _).trans (jump_diff b (e.trans (by norm_num)) h)
  rw [Complex.sub_re] at y
  have v := le_mul_of_one_le_right (show 0 ≤ 2*(h:ℝ)+2 by positivity) l
  split
  · linarith only [y,v,show (0:ℝ) ≤ (1/2)^h by positivity]
  · linarith only [y,v,v₀,show (0:ℝ) ≤ (1/2)^h by positivity]

theorem wave_cost [Nontrivial E] (s : WaveGrid N m h k ρ) (Y : Rot E) (i : ℕ)
    (p : 0 ≤ c) (g : c ≤ 1 → ‖signal N Y (radial N ρ i)‖ ≤ 1/40) :
    (if 2 < wave N m ρ Y i then wave N m ρ Y i else 0) ≤
      (signal m Y (radial N ρ i)*(jump m Y (radial N ρ i))^h).re+(2*h+2)*c+(1/2)^h := by
  let z := radial N ρ i
  have r := s.quiet.extra
  have a : ‖z‖ ≤ 1 := (s.unit i).le.trans s.high
  have u : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [show ‖z‖ = ρ from s.unit i]; exact s.quiet.half
  have e := jump_near Y s.quiet.pos a u
  rw [show ‖z‖ = ρ from s.unit i] at e
  apply wave_step (jump_unit Y s.quiet.pos u) (e.trans s.quiet.acc) h (wave_bounds s Y i).1 p
  intro l
  have x := signal_trim Y (show m ≤ N by omega) a
  rw [show ‖z‖ = ρ from s.unit i] at x
  have y := norm_sub_norm_le (signal m Y z) (signal N Y z)
  rw [norm_sub_rev] at y
  have b : ‖signal N Y z‖ ≤ 1/40 := g l
  linarith only [x,y,s.quiet.trim,b]

end Front
end BGT.Gap.Power.Rotations
