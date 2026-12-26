/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermPay
public import PowerGap.PaymentChoices

/-! Apply the independent short packing estimate to the two sizes of blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}

variable {r b₀ B : ℕ}

def FastPilot (u : ℕ) : Prop := NestedScale u ∧ SwiftScale u

theorem fast_fee (pilot : NestedScale u) (big : 6000001 ≤ u)
    (low : 1500000 ≤ r) (high : r ≤ 2242200) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*335784 ≤ 500000*(j-(i+2))) (pay : i+2 ≤ j) :
    TermPayment u B (2*u^r) b := by
  have up : 0 < u := by omega
  have uq : 2*500000+1 ≤ u^3 := (by decide : 2*500000+1 ≤ 6000001).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fit : (u^3)^500000 ≤ 2*u^r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up low).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,vq,f,c⟩ := Fractional.round (n:=2*u^r) (T:=u^3) (D:=500000)
    (by decide) uq fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    rw [← Nat.mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u))
  have length : v^168888 ≤ u^757550 :=
    cover_compare (r:=r) (x:=168888) (y:=757550) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^335784 ≤ u^(j-(i+2)) := cover_compare (r:=r) (x:=335784) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,500000,335784,2^(v^168888),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp (2*u^r) f c x hx,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^335784)*b = 4*(u^r*b)*v^335784 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

/-- The discarded dimension has an additional saving when the initial
dimension exceeds the cutoff for the sharper spectral estimate. -/
def bulkSaving (e : ℕ) := if 2850000 ≤ e then 500000 else 378900

theorem swift_fee (pilot : SwiftScale u) (big : 6000001 ≤ u)
    (low : 1500000 ≤ r) (high : r ≤ 2500100) (count : b ≤ u^3000001)
    (size : u^r*b ≤ u^i) (cost : u^j ≤ B)
    (line : (r+1)*361843 ≤ 500000*(j-(i+2))) (pay : i+2 ≤ j) :
    TermPayment u B (2*u^r) b := by
  have up : 0 < u := by omega
  have uq : 2*500000+1 ≤ u^3 := (by decide : 2*500000+1 ≤ 6000001).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fit : (u^3)^500000 ≤ 2*u^r := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up low).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,vq,f,c⟩ := Fractional.round (n:=2*u^r) (T:=u^3) (D:=500000)
    (by decide) uq fit
  have e : v^500000 ≤ u^(r+1) := by
    rw [pow_succ' u r]
    rw [← Nat.mul_assoc] at c
    exact c.trans (Nat.mul_le_mul_right _ (by omega : 2*2 ≤ u))
  have length : v^148420 ≤ u^757550 :=
    cover_compare (r:=r) (x:=148420) (y:=757550) up e
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right high 1)).trans (by decide))
  have cap : v^361843 ≤ u^(j-(i+2)) := cover_compare (r:=r) (x:=361843) (y:=j-(i+2)) up e line
  have vp : u ≤ v := (Nat.le_self_pow (by decide) _).trans vq
  refine ⟨count,v,500000,361843,2^(v^148420),2*u^r,by decide,by decide,by decide,f,
    fun x hx => pilot v vp (2*u^r) f c x hx,vq,by positivity,
    Nat.pow_le_pow_right (by decide) length,le_refl _,?_⟩
  rw [show 2*u^r*(2*v^361843)*b = 4*(u^r*b)*v^361843 by ring]
  have p : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_self_pow (by decide) u)
  refine (Nat.mul_le_mul (Nat.mul_le_mul p size) cap).trans ?_
  rw [← pow_add,← pow_add,show 2+i+(j-(i+2)) = j by omega]
  exact cost

theorem first_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2262350 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d) (dmax : d ≤ u^(e+1)) (cap : d ≤ u^3000001)
    (cost : b*u^(e-757900) ≤ d) :
    TermPayment u (d*u^1505991) (2*u^(e-757900)) b := by
  have p := pow_pos (by omega : 0 < u) (e-757900)
  have q := (Nat.le_mul_of_pos_right b p).trans (cost.trans cap)
  have a : u^(e-757900)*b ≤ u^(e+1) := by rw [mul_comm];exact cost.trans dmax
  have h : u^(e+1505991) ≤ d*u^1505991 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  exact fast_fee pilot.1 big (by omega) (by omega) q a h (by omega) (by omega)

theorem second_fee (pilot : FastPilot u) (big : 6000001 ≤ u) (low : 2262350 ≤ e)
    (high : e ≤ 3000001) (dmin : u^e ≤ d)
    (cost : 4*b < u^(e-bulkSaving e)+4*u^(e-757900)) :
    TermPayment u (d*u^1505991) b 1 := by
  have up : 0 < u := by omega
  have bounds : 378900 ≤ bulkSaving e ∧ bulkSaving e ≤ 500000 ∧ e-bulkSaving e ≤ 2500100 := by
    unfold bulkSaving
    split <;> omega
  have a : u^(e-bulkSaving e)*1 ≤ u^(e-bulkSaving e) := (mul_one _).le
  have h : u^(e+1505991) ≤ d*u^1505991 := by rw [pow_add];exact Nat.mul_le_mul_right _ dmin
  have f := swift_fee pilot.2 big (by omega) (by omega)
    (one_le_pow₀ (by omega : 1 ≤ u) : 1 ≤ u^3000001) a h (by omega) (by omega)
  have j := Nat.pow_le_pow_right up (by omega : e-757900 ≤ e-bulkSaving e)
  exact f.mono le_rfl (by omega) le_rfl

end Sketch
end BGT.Gap.Power.Rotations
