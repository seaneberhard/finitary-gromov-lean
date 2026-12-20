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

set_option exponentiation.threshold 3300000000

variable {t u d : ℕ}

theorem rank_floor {m : ℕ} (pos : 0 < m) (sub : d ≤ m) (big : 6000001 ≤ t) (y : t ≤ u) (dim : d ≤ t^3000001)
    (limit : m*u^1899999 ≤ 16*d^2) :
    ∃ z, z + blockDepth u blockRank d ≤ stageCount u ∧ ∀ i, z ≤ i → i < stageCount u →
      2 ≤ (↑(2^(t^1899998):ℕ):ℝ)*(outer (big.trans y)).δ i := by
  obtain ⟨h,p⟩ := rank_cost pos sub (big.trans y) (dim.trans (Nat.pow_le_pow_left y _)) limit
  refine ⟨stageCount u - blockDepth u blockRank d,by omega,?_⟩
  intro i le hi
  apply geometric_floor _ hi.le
  refine (Nat.mul_le_mul_right _ (show stageCount u-i+2 ≤ blockDepth u blockRank d+2 by omega)).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 1069 ≠ 0)).mp
  refine p.trans ((Nat.pow_le_pow_left dim 677).trans ?_)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem rank_scale {m : ℕ} (pos : 0 < m) (bound : m ≤ t^3000001) (big : 6000001 ≤ t) (lower : t ≤ u)
    (test : RankExpansion (outer (big.trans lower)) (u^1897949)
      u (stageCount u) blockRank (2^(u^1899975)) (u^4900004) m) :
    CoveredProducts (2^(t^1899998)) m (2^(m*u^1899999)) (u^4900004) := by
  intro F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have cap := bound.trans (Nat.pow_le_pow_left lower 3000001)
  have q := big.trans lower
  have scale : m*u^4900000 ≤ u^3000001*(m*u^1899999) := by
    rw [mul_left_comm,← pow_add]
  refine rank_packing (a := outer q) (p := 2^(t^1899998)) (by positivity) scale (by positivity)
    cap (by omega) blockRank_steps (fun k => Nat.pow_le_pow_right (by omega) (blockRank_base k))
    (rank_power_room q (by decide)) (by unfold stageCount;rw [← pow_add]) ?_ ?_
    (fun _ sm => rank_floor pos sm big lower (sm.trans bound)) test W B dim
  · intro k
    change widthAt (u^3000001) 4 k ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (k:ℝ)/(u^3000001:ℕ) := by positivity
    linarith only [h]
  · unfold outer
    apply roomy_geometric

end Sketch
end BGT.Gap.Power.Rotations
