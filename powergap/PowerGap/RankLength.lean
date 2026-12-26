/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankSchedule

/-! Bounding the remaining tolerance cost by the 50219/100000 power of the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 25000000

variable {u d e : ℕ}

theorem rank_entry (big : 6000001 ≤ u) (d : ℕ)
    (limit : u^4506600 ≤ 32*u^3000001*d) : u^1506597 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^3000001)
  apply le_trans _ limit
  calc
    _ ≤ u*u^3000001*u^1506597 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(3000001+1+1506597) := by rw [← pow_succ',← pow_add]
    _ ≤ u^4506600 := Nat.pow_le_pow_right p (by decide)

theorem dense_entry (big : 6000001 ≤ u) (d : ℕ)
    (limit : u^4552201 ≤ 32*u^3000001*d) : u^1552198 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^3000001)
  apply le_trans _ limit
  calc
    _ ≤ u*u^3000001*u^1552198 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(3000001+1+1552198) := by rw [← pow_succ',← pow_add]
    _ ≤ u^4552201 := Nat.pow_le_pow_right p (by decide)

theorem last_entry (big : 6000001 ≤ u) (d : ℕ)
    (limit : u^4602702 ≤ 32*u^3000001*d) : u^1602699 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^3000001)
  apply le_trans _ limit
  calc
    _ ≤ u*u^3000001*u^1602699 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(3000001+1+1602699) := by rw [← pow_succ',← pow_add]
    _ ≤ u^4602702 := Nat.pow_le_pow_right p (by decide)

theorem near_entry (big : 6000001 ≤ u) (d : ℕ)
    (limit : u^4515693 ≤ 32*u^3000001*d) : u^1515690 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^3000001)
  apply le_trans _ limit
  calc
    _ ≤ u*u^3000001*u^1515690 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(3000001+1+1515690) := by rw [← pow_succ',← pow_add]
    _ ≤ u^4515693 := Nat.pow_le_pow_right p (by decide)

theorem rank_time (big : 6000001 ≤ u) (lo : 1874380 ≤ e) (hi : e ≤ 3000001)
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

private theorem rank_length_depth {e : ℕ} (lo : 2694900 ≤ e) :
    e+2-blockRank e ≤ max (e+2-2252850) ((e-1506599)/2+456) := by
  let z := max (e+2-2252850) ((e-1506599)/2+456)
  have h : e+2-z ≤ blockRank e := by
    rw [blockRank_agrees (by omega),splitAt_eq]
    apply le_max_of_le_right
    apply le_min
    · have a : (e-1506599)/2+456 ≤ z := le_max_right _ _
      omega
    apply le_min
    · have a : (e-1506599)/2+456 ≤ z := le_max_right _ _
      apply le_max_of_le_right
      apply le_min <;> omega
    · have b : e+2-2252850 ≤ z := le_max_left _ _
      omega
  change e+2-blockRank e ≤ z
  omega

private theorem rank_length_bound {e z v : ℕ} (choice : v = 594723 ∨ v = 699680 ∧ 2903898 ≤ e ∨ v = 725041 ∧ 2954399 ≤ e ∨ v = 743375 ∧ 2990907 ≤ e) (lo : 2694900 ≤ e) (hi : e ≤ 3000001)
    (bound : z ≤ max (e+2-2252850) ((e-1506599)/2+456)) :
    z ≤ 747169 ∧ (max z v+1+758615)*100000 ≤ e*50219 := by
  rw [le_max_iff] at bound
  rcases bound with a|b <;> omega

theorem rank_cost {v : ℕ} (big : 6000001 ≤ u) (dim : d ≤ u^3000001)
    (low : u^2694900 ≤ d) (choice : v = 594723 ∨ v = 699680 ∧ u^2903898 ≤ d ∨ v = 725041 ∧ u^2954399 ≤ d ∨ v = 743375 ∧ u^2990907 ≤ d) :
    blockDepth u blockRank d + u^v ≤ stageCount u ∧
    ((blockDepth u blockRank d + 2 + u^v)*u^758615)^100000 ≤ d^50219 := by
  let e := Nat.log u d
  have p : 1 < u := by omega
  have lo : 2694900 ≤ e := Nat.le_log_of_pow_le p low
  have hi : e ≤ 3000001 := (Nat.log_mono_right dim).trans_eq (Nat.log_pow p 3000001)
  have h := rank_time big (by omega : 1874380 ≤ e) hi (rfl : Nat.log u d = e)
  have a : e+2-blockRank e ≤ 747169 ∧ (max (e+2-blockRank e) v+1+758615)*100000 ≤ e*50219 := by
    have bound : e+2-blockRank e ≤ max (e+2-2252850) ((e-1506599)/2+456) := by
      apply rank_length_depth lo
    have cv : v = 594723 ∨ v = 699680 ∧ 2903898 ≤ e ∨ v = 725041 ∧ 2954399 ≤ e ∨ v = 743375 ∧ 2990907 ≤ e :=
      choice.imp_right (fun both => both.imp
        (fun h => ⟨h.1,Nat.le_log_of_pow_le p h.2⟩) (fun more => more.imp
        (fun h => ⟨h.1,Nat.le_log_of_pow_le p h.2⟩) (fun h => ⟨h.1,Nat.le_log_of_pow_le p h.2⟩)))
    exact rank_length_bound cv lo hi bound
  constructor
  · have bound := ((Nat.le_add_right _ 2).trans h).trans (Nat.pow_le_pow_right (by omega) a.1)
    have extra := Nat.pow_le_pow_right p.le (show v ≤ 747169 by omega)
    refine le_trans (Nat.add_le_add bound extra) ?_
    rw [← two_mul,stageCount,pow_succ' u 747169]
    exact Nat.mul_le_mul_right _ (by omega)
  let M := max (e+2-blockRank e) v
  have h' : blockDepth u blockRank d + 2 + u^v ≤ u^(M+1) := by
    rw [pow_succ' u M]
    exact (Nat.add_le_add (h.trans (Nat.pow_le_pow_right p.le (le_max_left _ _)))
      (Nat.pow_le_pow_right p.le (le_max_right _ _))).trans
        ((two_mul (u^M)).symm.le.trans (Nat.mul_le_mul_right (u^M) (by omega : 2 ≤ u)))
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h') 100000).trans ?_
  rw [← pow_add,← pow_mul]
  have pos : 0 < d := (pow_pos (by omega : 0 < u) _).trans_le low
  refine (Nat.pow_le_pow_right (by omega) a.2).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ pos.ne') _

end BGT.Gap.Power.Rotations
