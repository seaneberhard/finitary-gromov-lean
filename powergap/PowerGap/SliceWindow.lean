/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceTowers
public import PowerGap.SliceBase
public import PowerGap.SliceSlots
public import PowerGap.SliceCap

/-! The binary packing hypotheses in a selected block. -/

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
theorem Design.slice_limit (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (hp : 0 ≤ h) (hs : h*(power t 18000000)^4 ≤ 1) :
    SliceLimit E Q J K t (t^(e-2)) (digitRank t e) 2 h
      (tower t 796710)⁻¹ (power t 18000000) (tower t 796910)⁻¹ := by
  obtain ⟨a,b,c⟩ := slice_uncertainty big (dR_nonneg E) (strong_dim big p.dim _ (by decide))
  exact ⟨hp,(d.slice_data scale p).base,slice_dimension big p.dim,slice_size big scale.hi,hs,
    inv_pos.mpr (tower_pos _ _),(digit_dimensions big scale d.rank).1,
    slice_slots big scale d.rank _ _,a,b,inv_nonneg.mpr (tower_pos _ _).le,c⟩

theorem slice_horizon (big : 6000001 ≤ t) :
    1+4*(t^796710)+2 ≤ 16^(t^788202) := by
  have a : t^796710 ≤ (2:ℕ)^(t^3) := by
    have u := polynomial_le_tower big (by decide : 796710 ≤ 10000000) 3 (by decide)
    unfold tower at u
    exact_mod_cast u
  have p : 1 ≤ t^796710 := one_le_pow₀ (by omega)
  refine (show 1+4*(t^796710)+2 ≤ 8*(2:ℕ)^(t^3) by omega).trans ?_
  refine (Nat.mul_le_mul (show 8 ≤ (2:ℕ)^3 by decide) le_rfl).trans ?_
  rw [← pow_add]
  apply le_trans _ (Nat.pow_le_pow_left (show 2 ≤ 16 by decide) _)
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add_right (by omega : 3 ≤ t) _).trans ?_
  simpa only [pow_one] using power_add (by omega : 2 ≤ t)
    (by decide : 1 < 788202) (by decide : 3 < 788202)

end Sketch
end BGT.Gap.Power.Rotations
