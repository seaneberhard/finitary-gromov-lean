/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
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

set_option exponentiation.threshold 1200000

theorem orbit_projected_rank (big : 600001 ≤ t) (scale : ArcScale t e (finrank ℝ E))
    (top : e ≤ 300000) (h : SparseAd t e W H) :
    finrank ℝ H ≤ finrank ℝ E*t^212554 := by
  have lo := scale.lo
  have room : 2*e+2-powerLength t (finrank ℝ E)+1 ≤ e+212554 := by
    unfold powerLength
    split
    · omega
    · rename_i small
      have k : e < 258000 := by
        by_contra! opposite
        exact small ((Nat.pow_le_pow_right (by omega : 0 < t) opposite).trans scale.lower)
      omega
  refine h.2.1.trans ?_
  calc
    _ ≤ t*t^(2*e+2-(powerLength t (finrank ℝ E))) := Nat.mul_le_mul_right _ (by omega)
    _ = t^(2*e+2-(powerLength t (finrank ℝ E))+1) := (pow_succ' t _).symm
    _ ≤ t^(e+212554) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ scale.lower

variable [Nontrivial E]

theorem SafeFamily.projected (p : SafeFamily t D J S R) (big : 600001 ≤ t)
    (scale : ArcScale t e (finrank ℝ E)) (s : ScalarList J K)
    (b : GapAt t e i D J) (thin : ThinFamily S R J)
    (fit : i+2 ≤ 21800) (lo : 153604 ≤ j) (hi : j ≤ 234700)
    (angle : max j 212554 < j+(i+i)) (top : e ≤ 300000) (h : SparseAd t e W H)
    (moved : ∀ x ∈ S, ‖adAverage W (t^(powerLength t (finrank ℝ E))) (point (R x))-point (R x)‖ ≤ invPower t (i+2)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  obtain ⟨Q,r,v,unit,u⟩ := fixed_images (v := fun x => point (R x)) h.2.2
    (fun _ _ => point_unit _) (gap_tiny big i) moved
  refine p.gap_count big scale s b thin fit (le_refl 153600) (by decide) (by omega)
    (by omega) (r.trans ((orbit_projected_rank big scale top h).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < t) (le_max_right j 212554)))))
    (le_max_left j 212554) (by omega)
    angle v unit ?_
  intro x hx y hy
  have a := u x hx y hy
  rw [point,point,frame_pair] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations
