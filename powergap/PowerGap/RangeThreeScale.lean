/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FineShadow
public import PowerGap.TightRound

/-! Rescaling an independent packing statement. The length and the fine
cover may be controlled by different input parameters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module

namespace Sketch
set_option exponentiation.threshold 25000000

variable {a b i j u v x y : ℕ}

/-- A shorter dimension scale for the local counting argument. -/
def RangeThreeScale (u : ℕ) : Prop :=
  ∀ v ≥ u, ∀ m : ℕ, m ≤ v^500000 → v^500000 ≤ 2*m → ∀ x ≥ v,
      CoveredProducts (2^(v^164173)) m (2^(m*x^356010)) (fineBits m v 356010 x)

theorem range_three_cutoff_power (ha : 24 ≤ a) (hb : 14*a ≤ b) :
    2*5136004+1 ≤ 6000001+2^a ∧ (6000001+2^a)^7 ≤ 6000001+2^b := by
  have h : 2*5136004+1 ≤ 2^a :=
    (by decide : 2*5136004+1 ≤ (2:ℕ)^24).trans (Nat.pow_le_pow_right (by decide) ha)
  have t : 6000001+2^a ≤ (2^a)^2 := by
    rw [sq]
    exact (show 6000001+2^a ≤ 2*2^a by omega).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,(Nat.pow_le_pow_left t 7).trans ?_⟩
  rw [← pow_mul,← pow_mul,show a*(2*7) = 14*a by omega]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (Nat.le_add_left _ _)

theorem range_three_round (big : 2*5136004+1 ≤ a) (lower : a^7 ≤ v) :
    ∃ w : ℕ, a ≤ w ∧ v^856018 ≤ w^5136004 ∧ w^5136004 ≤ v^856019 := by
  have ap : 0 < a := by omega
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans lower
  have high : a^5136004 ≤ v^856018 := by
    refine le_trans ?_ (Nat.pow_le_pow_left lower 856018)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap (by decide)
  obtain ⟨w,hw,lo,hi⟩ := Fractional.round (by decide) big high
  refine ⟨w,hw,lo,hi.trans ?_⟩
  rw [show 856019=856018+1 by decide,pow_succ' v 856018]
  exact Nat.mul_le_mul_right _ (by omega)

theorem range_three_compare (p : 0 < v) (bound : a^5136004 ≤ v^856019)
    (fit : 856019*i ≤ 5136004*j) : a^i ≤ v^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5136004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_left bound i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right p fit))

theorem range_three_dim (p : 0 < v) (low : v^856018 ≤ a^5136004)
    (fit : i*5136004 ≤ 856018*j) : v^i ≤ a^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5136004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_right p fit).trans
    ((pow_mul v 856018 j).le.trans (Nat.pow_le_pow_left low j))

theorem range_three_scale (big : 2*5136004+1 ≤ a) (lower : a^7 ≤ u)
    (h' : ∀ w ≥ a, ∀ z ≥ w, CoveredProducts (2^(w^985000)) (w^2999941)
      (2^(z^5135940)) (z^5136004)) :
    RangeThreeScale u := by
  intro v le
  have up : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < a) 7) lower
  have vp : 0 < v := up.trans_le le
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans (lower.trans le)
  obtain ⟨w,aw,wlo,whi⟩ := range_three_round big (lower.trans le)
  have height : 2^(w^985000) ≤ 2^(v^164173) :=
    Nat.pow_le_pow_right (by decide) (range_three_compare vp whi (by decide))
  have size : v^500000 ≤ w^2999941 := range_three_dim vp wlo (by decide)
  intro m dim wide
  refine fineBits_cover (G:=356009) (by omega) (by omega) (by decide) wide ?_ dim
  intro x vx
  have xp : 0 < x := vp.trans_le vx
  obtain ⟨z,_,zlo,zhi⟩ := range_three_round big (lower.trans (le.trans vx))
  have hi : (max w z)^5136004 ≤ x^856019 := by
    rcases le_total w z with b|b
    · rwa [max_eq_right b]
    rw [max_eq_left b]
    exact whi.trans (Nat.pow_le_pow_left vx _)
  have cost : (max w z)^5135940 ≤ x^(500000+356009) :=
    range_three_compare xp hi (by decide)
  have fine : x^(500000+356009+4) ≤ (max w z)^5136004 :=
    (Nat.pow_le_pow_right xp (by decide : 500000+356009+4 ≤ 856018)).trans
      (zlo.trans (Nat.pow_le_pow_left (le_max_right _ _) _))
  intro F _ _ _ _ W B sz card sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine h' w aw _ (le_max_left _ z) W B (sz.trans size)
    (card.trans (Nat.pow_le_pow_right (by decide) fine)) sep ?_
  intro X hX
  obtain ⟨Y,mem,err⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) height hX)
  refine ⟨Y,mem,err.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(w^985000):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations
