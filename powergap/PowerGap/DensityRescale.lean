/- Lean proofs for the group growth gap, 22 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankPacking
public import PowerGap.TightRound

/-! Using a stronger density parameter on the smaller starting dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 40000000

variable {a t u m : ℕ}

private theorem density_power {x y r p i j : ℕ} (xp : 0 < x) (rp : r ≠ 0)
    (high : y^r ≤ x^p) (line : p*i ≤ r*j) : y^i ≤ x^j := by
  apply (Nat.pow_le_pow_iff_left rp).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul y]
  exact (Nat.pow_le_pow_left high i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right xp line))


theorem density_threshold {b c C : ℕ} (hc : 24 ≤ c) (hb : 4*c ≤ b)
    (lim : 2*C+1 ≤ 2^24) :
    2*C+1 ≤ 6000001+2^c ∧ (6000001+2^c)^2 ≤ 6000001+2^b := by
  have h : (2:ℕ)^24 ≤ 2^c := Nat.pow_le_pow_right (by decide) hc
  have z : 6000001 ≤ (2:ℕ)^c := (by decide : 6000001 ≤ (2:ℕ)^24).trans h
  have p : 6000001+2^c ≤ (2^c)^2 := by
    rw [sq]
    exact (show 6000001+2^c ≤ 2*2^c by omega).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,(Nat.pow_le_pow_left p 2).trans ?_⟩
  rw [← pow_mul,← pow_mul,show c*(2*2) = 4*c by omega]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (Nat.le_add_left _ _)

/-- Bound the seed size in small dimensions by invoking an independent
packing theorem with a larger cover exponent, but a shorter word horizon.
Rounding the cover scale up costs one unit in the price comparison. -/
theorem density_rescale {D T F G C Q A B : ℕ} (qp : Q ≠ 0) (cp : C ≠ 0)
    (fit : Q ≤ 2*C) (area : Q*T ≤ C*D)
    (fee : (C+1)*B ≤ Q*A) (time : G ≤ F)
    (start : 2*Q+1 ≤ a) (base : a^2 ≤ t)
    (lower : t ≤ u) (dim : m ≤ t^D) (low : m ≤ u^T)
    (pack : ∀ v ≥ a, ∀ x ≥ v, CoveredProducts (2^(v^G)) (v^D) (2^(x^B)) (x^Q)) :
    CoveredProducts (2^(t^F)) m (2^(u^A)) (u^C) := by
  have ap : 0 < a := by omega
  have at₀ : a ≤ t := (Nat.le_self_pow (by decide) a).trans base
  have tp : 0 < t := by omega
  have up : 0 < u := by omega
  have high : a^Q ≤ u^C := by
    refine le_trans ?_ (Nat.pow_le_pow_left (base.trans lower) C)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap fit
  obtain ⟨x,xq,xf,xc⟩ := Fractional.round (by omega) start high
  have upper : x^Q ≤ u^(C+1) := by
    rw [pow_succ' u C]
    exact xc.trans (Nat.mul_le_mul_right _ (by omega))
  let v := min t x
  have vq : a ≤ v := le_min at₀ xq
  have vx : v ≤ x := min_le_right _ _
  have md : m ≤ v^D := by
    rcases le_total t x with h|h
    · rw [show v=t from min_eq_left h]
      exact dim
    rw [show v=x from min_eq_right h]
    exact low.trans (density_power (show 0 < x by omega) cp xf area)
  have height : 2^(v^G) ≤ 2^(t^F) := by
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.pow_le_pow_left (min_le_left t x) G).trans (Nat.pow_le_pow_right tp time)
  have cost : x^B ≤ u^A := density_power up qp upper fee
  intro E _ _ _ _ W Z sz card sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine pack v vq x vx W Z (sz.trans md) (card.trans (Nat.pow_le_pow_right (by decide) xf)) sep ?_
  intro X hX
  obtain ⟨Y,mem,err⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) height hX)
  refine ⟨Y,mem,err.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(v^G):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations
