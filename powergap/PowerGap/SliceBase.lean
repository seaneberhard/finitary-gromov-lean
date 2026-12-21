/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulsePacking
public import PowerGap.SliceControl

/-! A polynomial base suffices for the restricted commutator estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]

theorem slice_base (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^3000001) :
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (power t 18000000)^2 := by
  have u : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr dim
  have w : (d:ℝ)^2+1 ≤ power t 6000003 := by
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) u 2
    rw [sq (power _ _),power_mul] at e
    linarith only [e,power_one big 6000002,
      power_gain big (by decide : 6000002 < 6000003) (by norm_num : (2:ℝ) ≤ 6000001)]
  have v : 52*((d:ℝ)^2+1)^4+2 ≤ power t 24000013 := by
    have f := pow_le_pow_left₀ (by positivity) w 4
    rw [show (4:ℕ) = 2*2 by decide,pow_mul (power _ _),sq (power _ _),
      power_mul,sq (power _ _),power_mul] at f
    change ((d:ℝ)^2+1)^4 ≤ power t 24000012 at f
    linarith only [f,power_one big 24000012,
      power_gain big (by decide : 24000012 < 24000013) (by norm_num : (54:ℝ) ≤ 6000001)]
  refine (mul_le_mul u v (by positivity) (power_pos big _).le).trans_lt ?_
  rw [power_mul,sq,power_mul]
  have e := power_gain big (by decide : 27000014 < 36000000)
    (by norm_num : (2:ℝ) ≤ 6000001)
  linarith only [e,power_pos big 27000014]

theorem Design.slice_data (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K) :
    PulseData law t Q J K (power t 18000000) := by
  have g := d.pulse_data scale p
  exact ⟨p.units,d.moments,g.order,g.dim,
    le_trans (by norm_num) (power_big big _ (by decide)),slice_base big p.dim⟩

end Sketch
end BGT.Gap.Power.Rotations
