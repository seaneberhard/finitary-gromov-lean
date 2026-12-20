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
set_option exponentiation.threshold 2000000

variable {t i j d : ℕ}


namespace Sketch
variable {u k : ℕ}

theorem second_cost (x : AtScale t 254850 i u) (big : 4 ≤ t) (sm : i < 45151) :
    u^51901*u^121840 ≤ t^209341 := by
  have tp : 0 < t := by omega
  have a : u^254850 ≤ t^(254850+i+1) :=
    x.right.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans_eq (pow_succ' _ _).symm)
  have g : u^5 ≤ t^6 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 254850 ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm 5,pow_mul]
    refine (Nat.pow_le_pow_left a _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [← pow_add,← pow_mul,mul_comm _ 5,pow_mul,← pow_mul t]
  refine (Nat.pow_le_pow_left g _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right tp (by decide)

theorem double_floor (hi : lateIndex (u^300000) (t^300000) (u^212500) ≤ k)
    (endpt : k*u^212500 < u^300000) (x : AtScale t 254850 i u) (big : 4 ≤ t)
    (sm : i < 45151) :
    2 ≤ (↑(2^(t^209699):ℕ):ℝ)*
      (3*((2:ℝ)^(u^121840))^k / ((2:ℝ)^(u^121840))^(stageCount u+2)) := by
  have p := depth_cost (e := 121840) hi x big (by decide) (by decide)
    (by decide) sm (by decide)
  have q := second_cost x big sm
  have l : k < u^87500 := index_bound (by rw [← pow_add]) endpt
  have use : (stageCount u-k+2)*u^121840 ≤ t^209699 := by
    rw [show stageCount u-k+2 = u^87500-k+2+u^51901 by unfold stageCount; omega,add_mul]
    refine (Nat.add_le_add p q).trans ?_
    change t^209341+t^209341 ≤ _
    rw [← two_mul]
    exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact geometric_floor use (by unfold stageCount;omega)

theorem double_packing (big : 600001 ≤ t)
    (test : ∀ u, ∀ tu : t ≤ u,
      LimitedExpansion (outer (big.trans tu)) (2^(u^209550)) (u^509704)) :
    RotationPacking (2^(t^209700)) (t^300000) (2^(t^509700)) := by
  apply fixed_upgrade (r := 254850) (j := 45151) (l := 164547) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide)
  intro i hi u y F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have cap := Nat.pow_le_pow_left y.lower 300000
  refine late_packing (a := outer (big.trans y.lower)) (p := 2^(t^209699)) (by positivity)
    (late_fit cap) (by positivity) ?_ ?_ ?_ (test u y.lower) W B dim
  · change widthAt (u^300000) 4 _ ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (↑(lateIndex (u^300000) (t^300000) (u^212500)):ℝ)/(u^300000:ℕ) :=
      by positivity
    linarith only [h]
  · unfold outer
    apply roomy_geometric
  exact fun _ hk k' => double_floor hk k' y (by omega) hi


end Sketch
end BGT.Gap.Power.Rotations
