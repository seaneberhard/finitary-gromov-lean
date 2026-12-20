/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedScales
public import PowerGap.LatePacking

/-! Apply the bound on the original dimension before paying for the remaining selection steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {t u r i j l k a b m e d p : ℕ}

set_option exponentiation.threshold 25000000

def lateIndex (n m r : ℕ) := (n-m)/r

theorem late_fit {n : ℕ} (cap : m ≤ n) :
    m + lateIndex n m r*r ≤ n := by
  unfold lateIndex
  have y := Nat.div_mul_le_self (n-m) r
  omega

theorem depth_fit (hi : lateIndex (j*r) m r ≤ i) (rp : 0 < r) :
    (j-i+2)*r ≤ m+3*r := by
  have e := (Nat.div_lt_iff_lt_mul rp).mp (show (j*r-m)/r < i+1 from Nat.lt_succ_of_le hi)
  rw [Nat.succ_mul] at e
  rw [Nat.add_mul,Nat.sub_mul]
  omega

theorem depth_cost (hi : lateIndex (u^d) (t^d) (u^a) ≤ k)
    (x : AtScale t r i u) (big : 4 ≤ t) (lo : e ≤ a) (up : a ≤ d)
    (ok : e ≤ r) (sm : i < j) (fit : j+1 ≤ d-a) :
    (u^(d-a)-k+2)*u^e ≤ t^(d-a+e+1) := by
  have tp : 0 < t := by omega
  have upos := tp.trans_le x.lower
  let y := u^(d-a)-k+2
  have b : y*u^a ≤ t^d+3*u^a := by
    apply depth_fit _ (by positivity)
    rwa [← pow_add,Nat.sub_add_cancel up]
  have z : u^e ≤ t^(d-a+e) := (x.length big ok sm.le).trans
    (Nat.pow_le_pow_right tp (by omega))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos upos (a-e))
  calc
    _ = y*u^a := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le lo]
    _ ≤ t^d+3*u^a := b
    _ ≤ t^(d-a+e)*u^(a-e)+3*(t^(d-a+e)*u^(a-e)) := by
      apply Nat.add_le_add
      · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x.lower _))
        rw [← pow_add,show d-a+e+(a-e) = d by omega]
      · apply Nat.mul_le_mul_left
        refine le_trans ?_ (Nat.mul_le_mul_right _ z)
        rw [← pow_add,Nat.add_sub_of_le lo]
    _ = 4*t^(d-a+e)*u^(a-e) := by ring
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big)

end Sketch
end BGT.Gap.Power.Rotations
