/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NestedScale
public import PowerGap.RangeTwoScale
public import PowerGap.RangeThreeScale
public import PowerGap.RangeFourScale
public import PowerGap.RangeFiveScale
public import PowerGap.RangeSixScale
public import PowerGap.RangeSevenScale
public import PowerGap.SwiftScale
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

section
variable {u x y r v : ℕ}

theorem cover_compare (up : 0 < u) (top : v^500000 ≤ u^(r+1))
    (line : (r+1)*x ≤ 500000*y) : v^x ≤ u^y := by
  by_contra! h
  have z := Nat.pow_lt_pow_left h (by decide : (500000:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

theorem cover_fine (up : 0 < u) (xf : u^r ≤ v^500000)
    (line : x*500000 ≤ r*y) : u^x ≤ v^y := by
  apply (Nat.pow_le_pow_iff_left (by decide : (500000:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm y,pow_mul v]
  exact (Nat.pow_le_pow_right up line).trans
    ((pow_mul u r y).le.trans (Nat.pow_le_pow_left xf y))

end

variable {u e d i r b B v x y : ℕ}

theorem pilot_payment (pilot : NestedScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2259800)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*338347 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*169423 ≤ 500000*765730 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 169423) (y := 765730) up e span
  have p := cover_compare (r := r) (x := 338347) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^169423)) (D := 500000) (R := 338347) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_two_payment (pilot : RangeTwoScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2300500)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*341179 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*166423 ≤ 500000*765730 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 166423) (y := 765730) up e span
  have p := cover_compare (r := r) (x := 341179) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^166423)) (D := 500000) (R := 341179) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_three_payment (pilot : RangeThreeScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2341500)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*344013 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*163506 ≤ 500000*765730 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 163506) (y := 765730) up e span
  have p := cover_compare (r := r) (x := 344013) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^163506)) (D := 500000) (R := 344013) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_four_payment (pilot : RangeFourScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2379100)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*346678 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*160923 ≤ 500000*765730 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 160923) (y := 765730) up e span
  have p := cover_compare (r := r) (x := 346678) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^160923)) (D := 500000) (R := 346678) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_five_payment (pilot : RangeFiveScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2420500)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*349179 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*158173 ≤ 500000*765730 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 158173) (y := 765730) up e span
  have p := cover_compare (r := r) (x := 349179) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^158173)) (D := 500000) (R := 349179) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_six_payment (pilot : RangeSixScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2455400)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*351678 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*155923 ≤ 500000*765730 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 155923) (y := 765730) up e span
  have p := cover_compare (r := r) (x := 351678) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^155923)) (D := 500000) (R := 351678) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

theorem range_seven_payment (pilot : RangeSevenScale u) (big : 6000001 ≤ u)
    (low : 500000 ≤ r) (high : r ≤ 2491400)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*353844 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*153672 ≤ 500000*765730 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 153672) (y := 765730) up e span
  have p := cover_compare (r := r) (x := 353844) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^153672)) (D := 500000) (R := 353844) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq _ a c x y) p (by omega)

end Sketch
end BGT.Gap.Power.Rotations
