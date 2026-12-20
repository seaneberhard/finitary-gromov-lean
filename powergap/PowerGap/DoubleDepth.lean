/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DoubleSchedule
public import PowerGap.LateBudget

/-! The smaller blocks can use their own sequence of tolerances without exceeding the original length budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 10000000

variable {t i j d : ℕ}


namespace Sketch
variable {u k : ℕ}

theorem second_cost (x : AtScale t 253200 i u) (big : 4 ≤ t) (sm : i < 46801) :
    u^47401*u^126240 ≤ t^206151 := by
  have tp : 0 < t := by omega
  have a : u^253200 ≤ t^(253200+i+1) :=
    x.right.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans_eq (pow_succ' _ _).symm)
  have g : u^27 ≤ t^32 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 253200 ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm 27,pow_mul]
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
  rw [← pow_add,← pow_mul,mul_comm _ 27,pow_mul,← pow_mul t]
  refine (Nat.pow_le_pow_left g _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right tp (by decide)

theorem double_floor (hi : lateIndex (u^300000) (t^300000) (u^220090) ≤ k)
    (endpt : k*u^220090 < u^300000) (x : AtScale t 253200 i u) (big : 4 ≤ t)
    (sm : i < 46801) :
    2 ≤ (↑(2^(t^206399):ℕ):ℝ)*
      (3*((2:ℝ)^(u^126240))^k / ((2:ℝ)^(u^126240))^(stageCount u+2)) := by
  have p := depth_cost (e := 126240) hi x big (by decide) (by decide)
    (by decide) sm (by decide)
  have q := second_cost x big sm
  have l : k < u^79910 := index_bound (by rw [← pow_add]) endpt
  have use : (stageCount u-k+2)*u^126240 ≤ t^206399 := by
    rw [show stageCount u-k+2 = u^79910-k+2+u^47401 by unfold stageCount; omega,add_mul]
    refine (Nat.add_le_add p q).trans ?_
    change t^206151+t^206151 ≤ _
    rw [← two_mul]
    exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact geometric_floor use (by unfold stageCount;omega)

theorem double_packing (big : 600001 ≤ t)
    (test : ∀ u, ∀ tu : t ≤ u,
      LimitedExpansion (outer (big.trans tu)) (2^(u^206250)) (u^506404)) :
    RotationPacking (2^(t^206400)) (t^300000) (2^(t^506400)) := by
  apply fixed_upgrade (r := 253200) (j := 46801) (l := 159597) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide)
  intro i hi u y F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have cap := Nat.pow_le_pow_left y.lower 300000
  refine late_packing (a := outer (big.trans y.lower)) (p := 2^(t^206399)) (by positivity)
    (late_fit cap) (by positivity) ?_ ?_ ?_ (test u y.lower) W B dim
  · change widthAt (u^300000) 4 _ ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (↑(lateIndex (u^300000) (t^300000) (u^220090)):ℝ)/(u^300000:ℕ) :=
      by positivity
    linarith only [h]
  · unfold outer
    apply roomy_geometric
  exact fun _ hk k' => double_floor hk k' y (by omega) hi


end Sketch
end BGT.Gap.Power.Rotations
