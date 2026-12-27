/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridProbe
public import PowerGap.FrontSievePhaseWindow

/-! The phase depth and the logarithmic grid precision fit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem probe_depth (e : ℕ) (h : (2*probeBits (2^e))^(2*10^49) ≤ t) :
    10^49*(1+4*(2^e+6)) ≤ t := by
  have a := (Nat.le_self_pow (by decide : 2*10^49 ≠ (0:ℕ)) _).trans h
  unfold probeBits at a
  have b := Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) (2^e)
  have s : 0 < (2:ℕ)^e := by positivity
  omega

theorem probe_enough (l : ℕ) :
    128*(l:ℝ)^2 ≤ probeBits l*(1/10^52:ℝ)^2 := by
  unfold probeBits
  push_cast
  linarith only [sq_nonneg (l:ℝ)]

theorem probe_pulse : (2*Growth.Sieve.Phases.pulse 6)^2 ≤ (1/10^24:ℝ) := by
  norm_num [Growth.Sieve.Phases.pulse]

end Front
end BGT.Gap.Power.Rotations
