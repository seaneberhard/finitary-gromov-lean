/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankLength
public import PowerGap.RankPacking
public import PowerGap.LateBudget

/-! Applying the dimension-dependent rank test at every adjusted scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 32000000

variable {t u d : ℕ}

theorem rank_floor (big : 600001 ≤ t) (y : t ≤ u) (dim : d ≤ t^300000)
    (limit : u^500850 ≤ 16*d^2) :
    ∃ z, z + blockDepth u blockRank d ≤ stageCount u ∧ ∀ i, z ≤ i → i < stageCount u →
      2 ≤ (↑(2^(t^200849):ℕ):ℝ)*(outer (big.trans y)).δ i := by
  obtain ⟨h,p⟩ := rank_cost (big.trans y) (dim.trans (Nat.pow_le_pow_left y _)) limit
  refine ⟨stageCount u - blockDepth u blockRank d,by omega,?_⟩
  intro i le hi
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ (show stageCount u-i+2 ≤ blockDepth u blockRank d+2 by omega)).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 118 ≠ 0)).mp
  refine p.trans ((Nat.pow_le_pow_left dim 79).trans ?_)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem rank_scale (big : 600001 ≤ t) (lower : t ≤ u)
    (test : RankExpansion (outer (big.trans lower)) (u^198800)
      u (stageCount u) blockRank (2^(u^200700)) (u^500854)) :
    CoveredProducts (2^(t^200849)) (t^300000) (2^(u^500850)) (u^500854) := by
  intro F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have cap := Nat.pow_le_pow_left lower 300000
  have q := big.trans lower
  refine rank_packing (a := outer q) (p := 2^(t^200849)) (by positivity)
    cap (by omega) blockRank_steps (fun k => Nat.pow_le_pow_right (by omega) (blockRank_base k))
    (power_room q (by decide)) (by unfold stageCount;rw [← pow_add]) ?_ ?_
    (fun _ => rank_floor big lower) test W B dim
  · intro k
    change widthAt (u^300000) 4 k ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (k:ℝ)/(u^300000:ℕ) := by positivity
    linarith only [h]
  · unfold outer
    apply roomy_geometric

theorem rank_upgrade (big : 600001 ≤ t)
    (test : ∀ u, ∀ tu : t ≤ u, RankExpansion (outer (big.trans tu)) (u^198800)
      u (stageCount u) blockRank (2^(u^200700)) (u^500854)) :
    RotationPacking (2^(t^200850)) (t^300000) (2^(t^500850)) := by
  apply fixed_upgrade (r := 250425) (j := 49576) (l := 151272) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide)
  intro i _ u y F _ _ _ _ W B dim size sep _ cover
  exact rank_scale big y.lower (test u y.lower) W B dim size sep cover

end Sketch
end BGT.Gap.Power.Rotations
