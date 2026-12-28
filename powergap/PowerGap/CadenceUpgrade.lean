/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CadenceCeiling

/-! The ordinary rotation estimate follows uniformly from the arbitrary-cover bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

def CadenceCover (t : ℕ) := ∀ u ≥ t,
  CoveredProducts (2^(t^27187999)) (t^74767000) (2^(u^101955000)) (u^101955512)

theorem cadence_cover_to_rotation {t : ℕ} (big : 120000000 ≤ t) (given : CadenceCover t) :
    RotationPacking (2^(t^27188000)) (t^74767000) (2^(t^101955000)) := by
  by_contra bad
  obtain ⟨i,u,F,a,b,e,w,G,C,_,scale,v⟩ := trouble
    (a:=3398497) (r:=50977500) (j:=23789501) (d:=74767000) (h:=27188000)
    (by omega) (by decide) (by omega) (by omega) (by decide) (by decide) bad
  have up : 0 < u := by have := scale.lower; omega
  have cnt := v.num.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right up (by decide : 2*50977500+4 ≤ 101955512)))
  exact (given u scale.lower G C v.dim cnt v.packed v.full.2).not_ge v.high

theorem rotation_of_cadence_cover (b : ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, CadenceCover t) :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T,
      RotationPacking (2^(t^27188000)) (t^74767000) (2^(t^101955000)) := by
  obtain ⟨T,h,u⟩ := b
  exact ⟨T,by omega,fun t ht => cadence_cover_to_rotation (by omega) (u t ht)⟩

end Front
end BGT.Gap.Power.Rotations
