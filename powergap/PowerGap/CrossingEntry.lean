/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingFloor
public import PowerGap.CrossingUpgrade
public import PowerGap.CrossingPacking

/-! A concrete cutoff, retaining all uses of the covering estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

theorem crossing_rotation_at {u r k L t : ℕ} (old : Earlier u) (cp : Prior r 1506598 4506600)
    (p : 10^160 ≤ L) (huge : 2^100000 ≤ k)
    (h : (((((coverStart u r k L)^22)^23)^23)^24)^24 ≤ t) :
    RotationPacking (2^(t^27188000)) (t^73407600) (2^(t^100595600)) := by
  obtain ⟨big,a,base,g,x,xp⟩ := crossing_scale p huge ((Nat.le_self_pow (by decide : (23:ℕ) ≠ 0) _).trans ((Nat.le_self_pow (by decide : (23:ℕ) ≠ 0) _).trans ((Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) _).trans ((Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) _).trans h))))
  have next := crossing_ready old cp p huge
  apply crossing_cover_to_rotation (by omega)
  intro y ty E _ _ _ _ G C
  exact crossing_packing old next g xp ty base a h G C

end Front
end BGT.Gap.Power.Rotations
