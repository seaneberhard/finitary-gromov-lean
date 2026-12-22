/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankLength
public import PowerGap.ReserveExpansion
public import PowerGap.VariableRecords
public import PowerGap.LateBudget

/-! Applying the dimension-dependent rank test at every adjusted scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t u d : ℕ}

private theorem rank_stretch {t a b c x : ℕ} (pos : 0 < t) (h : a*b ≤ c*x) :
    (t^a)^b ≤ (t^c)^x := by
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right pos h

theorem rank_floor {b v : ℕ} (big : 6000001 ≤ t) (y : t ≤ u) (dim : d ≤ t^3000001)
    (low : u^2594000 ≤ d) (choice : v = 460000 ∨ v = 662000 ∧ u^2870000 ≤ d ∨ v = 718000 ∧ u^2973000 ≤ d)
    (width : b ≤ u^v) :
    ∃ z, z + blockDepth u blockRank d ≤ stageCount u-b ∧ ∀ i, z ≤ i → i < stageCount u-b →
      2 ≤ (↑(2^(t^1549998):ℕ):ℝ)*(outer (big.trans y)).δ i := by
  obtain ⟨h,p⟩ := rank_cost (big.trans y) (dim.trans (Nat.pow_le_pow_left y _)) low choice
  refine ⟨stageCount u - b - blockDepth u blockRank d,by omega,?_⟩
  intro i le hi
  apply geometric_floor _ (by unfold reservedStages; omega)
  refine (Nat.mul_le_mul_right _ (show reservedStages u-i+2 ≤ blockDepth u blockRank d+2+u^v by unfold reservedStages; omega)).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 100000 ≠ 0)).mp
  refine p.trans ((Nat.pow_le_pow_left dim 51661).trans ?_)
  exact rank_stretch (by omega) (by decide)

theorem rank_scale {m : ℕ} (bound : m ≤ t^3000001) (big : 6000001 ≤ t) (lower : t ≤ u)
    (small : ∀ d ≤ m, 0 < d → d ≤ u^2594000 →
      CoveredProducts (2^(t^1549998)) d (2^(u^4550000)) (u^4550004))
    (test : ReserveExpansion (u^4576000) (u^4670000) (u^718000) (u^662000) (u^460000) (outer (big.trans lower)) (u^1547949)
      u (stageCount u) blockRank (2^(u^1549975)) (u^4550004) m) :
    CoveredProducts (2^(t^1549998)) m (2^(u^4550000)) (u^4550004) := by
  intro F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have cap := bound.trans (Nat.pow_le_pow_left lower 3000001)
  have q := big.trans lower
  have scale := Nat.mul_le_mul_right (u^4550000) cap
  have up : 1 < u := by omega
  have stages : stageCount u * u^2269991 ≤ u^3000001 := by
    unfold stageCount
    rw [← pow_add]
  have fine : ∀ k, (outer q).ρ k ≤ 1/2000 := by
    intro k
    change widthAt (u^3000001) (9/2) k ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (k:ℝ)/(u^3000001:ℕ) := by positivity
    linarith only [h]
  have room : Roomy (outer q) := by
    unfold outer
    apply roomy_geometric
  have last : ∀ f ≤ m, f ≤ u^2870000 →
      CoveredProducts (2^(t^1549998)) f (2^(u^4550000)) (u^4550004) := by
    intro f sm low D _ _ _ _ U V dimV
    have raised : u^4550000 ≤ u^4670000 := Nat.pow_le_pow_right up.le (by decide)
    have total : f * u^4670000 ≤ u^3000001 * u^4550000 := by
      refine (Nat.mul_le_mul_right _ low).trans ?_
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right up.le (by decide)
    refine convex_packing (a := enriched (outer q) raised) (p := 2^(t^1549998))
      (by positivity) total (by positivity) (sm.trans cap) up blockRank_steps
      (fun k => Nat.pow_le_pow_right up.le (blockRank_base k))
      ((main_rank_price q).trans (Nat.mul_le_mul_left _ raised)) ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans stages) fine (fun i hi => room i hi)
      ?_ (test.smallest raised sm) U V dimV
    intro d hd count
    rcases le_total d (u^2594000) with x|y
    · have dp : 0 < d := by
        by_contra! n
        have z : 0 < u^4550000 := by positivity
        rw [show d=0 by omega] at count
        norm_num at count
        omega
      exact Or.inl (small d (hd.trans sm) dp x)
    exact Or.inr (rank_floor (v := 460000) (b := u^460000) big lower ((hd.trans sm).trans bound) y
      (Or.inl rfl) le_rfl)
  have dense : ∀ f ≤ m, f ≤ u^2973000 →
      CoveredProducts (2^(t^1549998)) f (2^(u^4550000)) (u^4550004) := by
    intro f sm low D _ _ _ _ U V dimV
    have raised : u^4550000 ≤ u^4576000 := Nat.pow_le_pow_right up.le (by decide)
    have total : f * u^4576000 ≤ u^3000001 * u^4550000 := by
      refine (Nat.mul_le_mul_right _ low).trans ?_
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right up.le (by decide)
    refine convex_packing (a := enriched (outer q) raised) (p := 2^(t^1549998))
      (by positivity) total (by positivity) (sm.trans cap) up blockRank_steps
      (fun k => Nat.pow_le_pow_right up.le (blockRank_base k))
      ((main_rank_price q).trans (Nat.mul_le_mul_left _ raised)) ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans stages) fine (fun i hi => room i hi)
      ?_ (test.small raised sm) U V dimV
    intro d hd _
    rcases le_total d (u^2870000) with x|y
    · exact Or.inl (last d (hd.trans sm) x)
    exact Or.inr (rank_floor (v := 662000) (b := u^662000) big lower ((hd.trans sm).trans bound)
      ((Nat.pow_le_pow_right up.le (by decide : 2594000 ≤ 2870000)).trans y)
      (Or.inr (Or.inl ⟨rfl,y⟩)) le_rfl)
  refine convex_packing (a := outer q) (p := 2^(t^1549998)) (by positivity) scale (by positivity)
    cap up blockRank_steps (fun k => Nat.pow_le_pow_right up.le (blockRank_base k))
    (main_rank_price q) ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans stages) fine room
    ?_ test.early W B dim
  intro d hd _
  rcases le_total d (u^2973000) with low|high
  · exact Or.inl (dense d hd low)
  exact Or.inr (rank_floor (v := 718000) big lower (hd.trans bound)
    ((Nat.pow_le_pow_right up.le (by decide : 2594000 ≤ 2973000)).trans high)
    (Or.inr (Or.inr ⟨rfl,high⟩)) le_rfl)

end Sketch
end BGT.Gap.Power.Rotations
