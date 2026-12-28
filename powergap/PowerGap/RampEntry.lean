/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.RampFloor
public import PowerGap.RampUpgrade
public import PowerGap.RampPacking

/-! A concrete cutoff, retaining both uses of the covering estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

theorem rotation_at {u r k L t : ℕ} (old : Earlier u) (cp : Prior r 1506598 4506600)
    (p : 10^160 ≤ L) (huge : 2^100000 ≤ k)
    (h : (coverStart u r k L)^22 ≤ t) :
    RotationPacking (2^(t^27188000)) (t^66459580) (2^(t^93647590)) := by
  obtain ⟨big,a,base,g,x,xp⟩ := prior_scale p huge h
  have next := prior_ready old cp p huge
  apply broad_to_rotation (by omega)
  intro y ty E _ _ _ _ G C
  exact larger_packing old next g xp ty base a h G C

end Front
end BGT.Gap.Power.Rotations
