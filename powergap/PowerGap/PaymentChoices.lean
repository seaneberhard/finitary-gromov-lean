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
    (low : 500000 ≤ r) (high : r ≤ 2400000)
    (sz : 3000013 ≤ B) (ct : b ≤ 3000001)
    (amount : (r+1)*385530 ≤ 500000*(B-(r+3))) :
    LocalPayment u r b B := by
  have up : 0 < u := by omega
  have size : 2*500000+1 ≤ u := (by decide : 2*500000+1 ≤ 6000001).trans big
  have span : (r+1)*174150 ≤ 500000*911700 :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide)
  have fit : u^500000 ≤ 2*u^r := (Nat.pow_le_pow_right up low).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨v,vq,a,c⟩ := Fractional.round (n := 2*u^r) (T := u) (D := 500000) (by decide) size fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    exact c.trans ((mul_assoc 2 2 (u^r)).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u)))
  have q := cover_compare (r := r) (x := 174150) (y := 911700) up e span
  have p := cover_compare (r := r) (x := 385530) (y := B-(r+3)) up e amount
  have vp : u ≤ v^2 := vq.trans (Nat.le_self_pow (by decide) v)
  exact make_payment (p := 2^(v^174150)) (D := 500000) (R := 385530) big sz ct
    (by decide) (by decide) (by decide) vp (by positivity)
    (Nat.pow_le_pow_right (by decide) q) a
    (fun x y => pilot v vq x y _ (by positivity) a) p (by omega)

end Sketch
end BGT.Gap.Power.Rotations
