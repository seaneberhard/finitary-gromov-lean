/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankSchedule

/-! Bounding the remaining tolerance cost by the 79/118 power of the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 1200000

variable {u d e : ℕ}

theorem rank_entry (big : 600001 ≤ u) (d : ℕ)
    (limit : u^500850 ≤ 32*u^300000*d) : u^200848 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^300000)
  apply le_trans _ limit
  calc
    _ ≤ u*u^300000*u^200848 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(300000+1+200848) := by rw [← pow_succ',← pow_add]
    _ ≤ u^500850 := Nat.pow_le_pow_right p (by decide)

theorem rank_time (big : 600001 ≤ u) (lo : 200848 ≤ e) (hi : e ≤ 300000)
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

theorem rank_volume (big : 600001 ≤ u) (d : ℕ)
    (limit : u^500850 ≤ 16*d^2) : u^250424 ≤ d := by
  have pos : 0 < u := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16)
  rw [← pow_mul]
  refine (Nat.mul_le_mul_right _ (by omega : 16 ≤ u)).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right pos (by decide)).trans limit

theorem rank_cost (big : 600001 ≤ u) (dim : d ≤ u^300000)
    (limit : u^500850 ≤ 16*d^2) :
    blockDepth u blockRank d ≤ stageCount u ∧
    ((blockDepth u blockRank d + 2)*u^133540)^118 ≤ d^79 := by
  let e := Nat.log u d
  have p : 1 < u := by omega
  have lo : 250424 ≤ e := Nat.le_log_of_pow_le p (rank_volume big d limit)
  have hi : e ≤ 300000 := (Nat.log_mono_right dim).trans_eq (Nat.log_pow p 300000)
  have h := rank_time big (by omega : 200848 ≤ e) hi (rfl : Nat.log u d = e)
  have a : e+2-blockRank e ≤ 67110 ∧ (e+2-blockRank e+133540)*118 ≤ e*79 := by
    unfold blockRank splitAt
    split <;> omega
  refine ⟨((Nat.le_add_right _ 2).trans h).trans (Nat.pow_le_pow_right (by omega) a.1),?_⟩
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 118).trans ?_
  rw [← pow_add,← pow_mul]
  have pos : 0 < d := (pow_pos (by omega : 0 < u) _).trans_le (rank_volume big d limit)
  refine (Nat.pow_le_pow_right (by omega) a.2).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ pos.ne') _

end BGT.Gap.Power.Rotations
