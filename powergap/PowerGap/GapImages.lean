/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedImages
public import PowerGap.GapRank
public import PowerGap.SparseAd
public import PowerGap.AverageMotion
public import PowerGap.RotationNets

/-! Approximate agreement of conjugates puts the image vectors in a small common range. A square test removes pairs with large real inner product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem orbit_projected_rank (big : 6000001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (top : e < 2234500) (fit : i+2 ≤ 311557) (rank : 2*i ≤ min 510016 (max 2016 (min e 3000001-2234500+16))) (h : SparseAd t e W H) :
    finrank ℝ H ≤ finrank ℝ E*t^(1511699-i) := by
  have room := projected_level big top scale.lower fit rank
  refine h.2.1.trans ?_
  calc
    _ ≤ t*t^(2*e+2-(powerLength t (finrank ℝ E))) := Nat.mul_le_mul_right _ (by omega)
    _ = t^(2*e+2-(powerLength t (finrank ℝ E))+1) := (pow_succ' t _).symm
    _ ≤ t^(e+(1511699-i)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ scale.lower

variable [Nontrivial E]

theorem SafeFamily.projected (p : SafeFamily t D J S R) (big : 6000001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (fit : i+2 ≤ 311557) (lo : 748222 ≤ j) (hi : j ≤ 1511799)
    (pos : 1 ≤ i) (angle : max j (1511699-i) < j+(i-1+(i-1))) {Y : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)}
    (cut : ‖Y*Hᗮ.starProjection‖ ≤ 1/2) (rank : finrank ℝ H ≤ finrank ℝ E*t^(1511699-i))
    (moved : ∀ x ∈ S, ‖Y (point (R x))-point (R x)‖ ≤ invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  obtain ⟨Q,r,v,unit,u⟩ := fixed_images (v := fun x => point (R x)) cut
    (fun _ _ => point_unit _) (gap_tiny big i) moved
  refine p.cheap_count big scale s b thin pos (by omega) (by omega) (by omega)
    (r.trans (rank.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < t) (le_max_right j (1511699-i))))))
    (le_max_left j (1511699-i)) (by omega)
    angle v unit ?_
  intro x hx y hy
  have a := u x hx y hy
  rw [point,point,frame_pair] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations
