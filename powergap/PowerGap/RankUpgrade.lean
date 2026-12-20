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

set_option exponentiation.threshold 100000000

variable {t u d : ℕ}

theorem rank_floor (big : 600001 ≤ t) (y : t ≤ u) (dim : d ≤ t^300001)
    (limit : u^495000 ≤ 16*d^2) :
    ∃ z, z + blockDepth u blockRank d ≤ stageCount u ∧ ∀ i, z ≤ i → i < stageCount u →
      2 ≤ (↑(2^(t^194998):ℕ):ℝ)*(outer (big.trans y)).δ i := by
  obtain ⟨h,p⟩ := rank_cost (big.trans y) (dim.trans (Nat.pow_le_pow_left y _)) limit
  refine ⟨stageCount u - blockDepth u blockRank d,by omega,?_⟩
  intro i le hi
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ (show stageCount u-i+2 ≤ blockDepth u blockRank d+2 by omega)).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 497 ≠ 0)).mp
  refine p.trans ((Nat.pow_le_pow_left dim 323).trans ?_)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem rank_scale {m : ℕ} (bound : m ≤ t^300001) (big : 600001 ≤ t) (lower : t ≤ u)
    (test : RankExpansion (outer (big.trans lower)) (u^192949)
      u (stageCount u) blockRank (2^(u^194975)) (u^495004) m) :
    CoveredProducts (2^(t^194998)) m (2^(u^495000)) (u^495004) := by
  intro F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have cap := bound.trans (Nat.pow_le_pow_left lower 300001)
  have q := big.trans lower
  refine rank_packing (a := outer q) (p := 2^(t^194998)) (by positivity)
    cap (by omega) blockRank_steps (fun k => Nat.pow_le_pow_right (by omega) (blockRank_base k))
    (rank_power_room q (by decide)) (by unfold stageCount;rw [← pow_add]) ?_ ?_
    (fun _ m => rank_floor big lower (m.trans bound)) test W B dim
  · intro k
    change widthAt (u^300001) 4 k ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (k:ℝ)/(u^300001:ℕ) := by positivity
    linarith only [h]
  · unfold outer
    apply roomy_geometric

end Sketch
end BGT.Gap.Power.Rotations
