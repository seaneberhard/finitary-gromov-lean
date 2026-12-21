/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankPacking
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
def NestedScale (u : ℕ) : Prop :=
  ∀ v ≥ u, ∀ x ≥ v, ∀ m : ℕ, 0 < m → m ≤ v^500000 →
    CoveredProducts (2^(v^174150)) m (2^(m*x^385530)) (x^885534)

theorem cutoff_power (ha : 24 ≤ a) (hb : 14*a ≤ b) :
    2*5313004+1 ≤ 6000001+2^a ∧ (6000001+2^a)^7 ≤ 6000001+2^b := by
  have h : 2*5313004+1 ≤ 2^a :=
    (by decide : 2*5313004+1 ≤ (2:ℕ)^24).trans (Nat.pow_le_pow_right (by decide) ha)
  have t : 6000001+2^a ≤ (2^a)^2 := by
    rw [sq]
    exact (show 6000001+2^a ≤ 2*2^a by omega).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,(Nat.pow_le_pow_left t 7).trans ?_⟩
  rw [← pow_mul,← pow_mul,show a*(2*7) = 14*a by omega]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans (Nat.le_add_left _ _)

theorem nested_round (big : 2*5313004+1 ≤ a) (lower : a^7 ≤ v) :
    ∃ w : ℕ, a ≤ w ∧ v^885534 ≤ w^5313004 ∧ w^5313004 ≤ v^885535 := by
  have ap : 0 < a := by omega
  have av : a ≤ v := (Nat.le_self_pow (by decide) a).trans lower
  have high : a^5313004 ≤ v^885534 := by
    refine le_trans ?_ (Nat.pow_le_pow_left lower 885534)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ap (by decide)
  obtain ⟨w,hw,lo,hi⟩ := Fractional.round (by decide) big high
  refine ⟨w,hw,lo,hi.trans ?_⟩
  rw [show 885535=885534+1 by decide,pow_succ' v 885534]
  exact Nat.mul_le_mul_right _ (by omega)

theorem nested_compare (p : 0 < v) (bound : a^5313004 ≤ v^885535)
    (fit : 885535*i ≤ 5313004*j) : a^i ≤ v^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5313004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm i,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_left bound i).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right p fit))

theorem nested_dim (p : 0 < v) (low : v^885534 ≤ a^5313004)
    (fit : i*5313004 ≤ 885534*j) : v^i ≤ a^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5313004:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm j,pow_mul a]
  exact (Nat.pow_le_pow_right p fit).trans
    ((pow_mul v 885534 j).le.trans (Nat.pow_le_pow_left low j))

theorem nested_scale (big : 2*5313004+1 ≤ a) (lower : a^7 ≤ u)
    (h : ∀ v ≥ a, ∀ x ≥ v, ∀ m : ℕ, 0 < m → m ≤ v^3000001 →
      CoveredProducts (2^(v^1044500)) m (2^(m*x^2312999)) (x^5313004)) :
    NestedScale u := by
  intro v le x vx m pos dim
  have up : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < a) 7) lower
  have vp : 0 < v := up.trans_le le
  have xp : 0 < x := vp.trans_le vx
  obtain ⟨w,aw,wlo,whi⟩ := nested_round big (lower.trans le)
  obtain ⟨z,_,zlo,zhi⟩ := nested_round big (lower.trans (le.trans vx))
  have hi : (max w z)^5313004 ≤ x^885535 := by
    rcases le_total w z with b|b
    · rwa [max_eq_right b]
    rw [max_eq_left b]
    exact whi.trans (Nat.pow_le_pow_left vx _)
  have height : 2^(w^1044500) ≤ 2^(v^174150) :=
    Nat.pow_le_pow_right (by decide) (nested_compare vp whi (by decide))
  have size : m ≤ w^3000001 := dim.trans (nested_dim vp wlo (by decide))
  have cost : m*(max w z)^2312999 ≤ m*x^385530 :=
    Nat.mul_le_mul_left _ (nested_compare xp hi (by decide))
  have fine : x^885534 ≤ (max w z)^5313004 :=
    zlo.trans (Nat.pow_le_pow_left (le_max_right _ _) _)
  intro F _ _ _ _ W B sz card sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine h w aw _ (le_max_left _ z) m pos size W B sz
    (card.trans (Nat.pow_le_pow_right (by decide) fine)) sep ?_
  intro X hX
  obtain ⟨Y,mem,err⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) height hX)
  refine ⟨Y,mem,err.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (↑(2^(w^1044500):ℕ):ℝ)) (Nat.cast_le.mpr height) _)

end Sketch
end BGT.Gap.Power.Rotations
