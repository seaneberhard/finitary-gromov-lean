/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankSchedule

/-! Bounding the remaining tolerance cost by the 677/1069 power of the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 25000000

variable {u d e : ℕ}

theorem rank_entry (big : 6000001 ≤ u) (d : ℕ)
    (limit : u^4900000 ≤ 32*u^3000001*d) : u^1899997 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^3000001)
  apply le_trans _ limit
  calc
    _ ≤ u*u^3000001*u^1899997 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(3000001+1+1899997) := by rw [← pow_succ',← pow_add]
    _ ≤ u^4900000 := Nat.pow_le_pow_right p (by decide)

theorem rank_time (big : 6000001 ≤ u) (lo : 1899997 ≤ e) (hi : e ≤ 3000001)
    (x : Nat.log u d = e) : blockDepth u blockRank d + 2 ≤ u^(e+2-blockRank e) := by
  have room := blockRank_budget lo hi
  have a := depth_digits (a := blockRank) (by omega) x
  have p : 1 ≤ u^(e+1-blockRank e) := one_le_pow₀ (by omega)
  unfold blockDepth
  dsimp only
  rw [x,show e+2-blockRank e = (e+1-blockRank e)+1 by omega,pow_succ']
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show e+4 ≤ u by omega))
  rw [show e+4=e+1+3 by omega,add_mul _ 3]
  omega

theorem rank_volume (big : 6000001 ≤ u) {m : ℕ} (pos : 0 < m) (dim : d ≤ m)
    (limit : m*u^1899999 ≤ 16*d^2) : u^1899997 ≤ d := by
  have tp : 0 < u := by omega
  have p : 0 < d := by
    by_contra! h
    rw [show d=0 by omega] at limit
    have a : 0 < m*u^1899999 := by positivity
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at limit
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 16*d)
  calc
    _ = d*(16*u^1899997) := by ring
    _ ≤ d*(u*u^1899997) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ m*u^1899999 := by
      rw [← pow_succ']
      exact Nat.mul_le_mul dim (Nat.pow_le_pow_right tp (by decide))
    _ ≤ _ := limit.trans_eq (by ring)

theorem rank_cost {m : ℕ} (pos : 0 < m) (sub : d ≤ m) (big : 6000001 ≤ u) (dim : d ≤ u^3000001)
    (limit : m*u^1899999 ≤ 16*d^2) :
    blockDepth u blockRank d ≤ stageCount u ∧
    ((blockDepth u blockRank d + 2)*u^1165050)^1069 ≤ d^677 := by
  let e := Nat.log u d
  have p : 1 < u := by omega
  have lo : 1899997 ≤ e := Nat.le_log_of_pow_le p (rank_volume big pos sub limit)
  have hi : e ≤ 3000001 := (Nat.log_mono_right dim).trans_eq (Nat.log_pow p 3000001)
  have h := rank_time big (by omega : 1899997 ≤ e) hi (rfl : Nat.log u d = e)
  have a : e+2-blockRank e ≤ 734843 ∧ (e+2-blockRank e+1165050)*1069 ≤ e*677 := by
    unfold blockRank splitAt
    split <;> omega
  refine ⟨((Nat.le_add_right _ 2).trans h).trans (Nat.pow_le_pow_right (by omega) a.1),?_⟩
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 1069).trans ?_
  rw [← pow_add,← pow_mul]
  have pos : 0 < d := (pow_pos (by omega : 0 < u) _).trans_le (rank_volume big pos sub limit)
  refine (Nat.pow_le_pow_right (by omega) a.2).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ pos.ne') _

end BGT.Gap.Power.Rotations
