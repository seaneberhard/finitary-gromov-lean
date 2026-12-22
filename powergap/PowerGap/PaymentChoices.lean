/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NestedDirect
public import PowerGap.LocalChunkInduction
public import PowerGap.LocalHypothesis

/-! The shorter packing bound covers every individual subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {u e d i r b B v x y : ℕ}

theorem pilot_payment (pilot : NestedScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2258500)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*347010 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*176006 ≤ 500000*795700 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 176006) (y := 795700) up e span
  have p := cover_compare (r := r) (x := 347010) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^176006)) (D := 500000) (R := 347010) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_two_payment (pilot : RangeTwoScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2339000)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*350843 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*170006 ≤ 500000*795700 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 170006) (y := 795700) up e span
  have p := cover_compare (r := r) (x := 350843) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^170006)) (D := 500000) (R := 350843) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_three_payment (pilot : RangeThreeScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2422500)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*356010 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*164173 ≤ 500000*795700 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 164173) (y := 795700) up e span
  have p := cover_compare (r := r) (x := 356010) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^164173)) (D := 500000) (R := 356010) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_four_payment (pilot : RangeFourScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2473000)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*361010 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*158506 ≤ 500000*795700 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 158506) (y := 795700) up e span
  have p := cover_compare (r := r) (x := 361010) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^158506)) (D := 500000) (R := 361010) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

end Sketch
end BGT.Gap.Power.Rotations
