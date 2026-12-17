/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Derived

/-! Uniform one-radius growth when a term of the derived series is
finite-by-nilpotent. The threshold depends only on the depth. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    {t k D : ℕ} {X : ℝ}

theorem fourth_interval (big : 1600 ≤ X) :
    ∃ t : ℕ, 1 ≤ t ∧ 100 * (t:ℝ)^2 * (2^t:ℝ)^4 ≤ X ∧ X < 6400 * (t:ℝ)^2 * (2^t:ℝ)^4 := by
  classical
  let f (n : ℕ) : ℝ := 100 * (n:ℝ)^2 * (2^n:ℝ)^4
  obtain ⟨n,hn⟩ := exists_nat_gt X
  have e : ∃ m : ℕ, X < f m := by
    refine ⟨n, hn.trans_le ?_⟩
    have h : (1:ℝ) ≤ (2^n:ℝ)^4 :=
      one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    unfold f
    have le : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n)
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))]
  have high := Nat.find_spec e
  have p : 0 < Nat.find e := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at high
    norm_num [f] at high
    linarith
  obtain ⟨t,he⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have low := Nat.find_min e (m := t)
  rw [he] at high low
  have tp : 1 ≤ t := by
    by_contra! ht
    rw [show t = 0 by omega] at high
    norm_num [f] at high
    linarith
  refine ⟨t,tp,le_of_not_gt (low (Nat.lt_succ_self t)),high.trans_le ?_⟩
  unfold f
  rw [pow_succ (2:ℝ) t,Nat.cast_succ]
  have one : (1:ℝ) ≤ t := by exact_mod_cast tp
  have le := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t+1)
    (by linarith : (t:ℝ)+1 ≤ 2*t) 2
  linarith only [mul_le_mul_of_nonneg_right le (show 0 ≤ (2^t:ℝ)^4 by positivity)]

theorem fourth_scale (big : 1600 ≤ X) (tp : 1 ≤ t) (hi : X < 6400 * (t:ℝ)^2 * (2^t:ℝ)^4) :
    X * (log X)^2 ≤ 36966400 * (((t:ℝ) * 2^t) * log 2)^4 := by
  have xp : 0 < X := by linarith
  have one : (1:ℝ) ≤ t := by exact_mod_cast tp
  have pos : (0:ℝ) < t := by linarith
  have two : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have half : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have k : log 6400 ≤ 13 := by
    have e := log_le_log (by norm_num : (0:ℝ) < 6400) (show (6400:ℝ) ≤ 2^13 by norm_num)
    rw [log_pow] at e
    norm_num at e
    linarith
  have h := log_le_log xp hi.le
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h
  push_cast at h
  have hl : log X ≤ 19*t := by
    linarith [log_le_sub_one_of_pos pos,mul_le_mul_of_nonneg_left two pos.le]
  have hn := log_nonneg (show 1 ≤ X by linarith)
  calc
    _ ≤ 6400 * (t:ℝ)^2 * (2^t:ℝ)^4 * (19*t)^2 :=
      mul_le_mul hi.le (pow_le_pow_left₀ hn hl 2) (by positivity) (by positivity)
    _ = 36966400 * (((t:ℝ) * 2^t) * (1/2))^4 := by ring
    _ ≤ _ := by gcongr

/-- The depth k is arbitrary. The hypothesis below includes the case
that the kth derived group is finite, with no bound on its cardinality. -/
theorem growth_derived (s : Alphabet S)
    (low : FiniteDown (derivedAt (gen S) k)) (nv : ¬Virtual (gen S))
    (big : 1600 ≤ X) (room : X * (4:ℝ)^k ≤ D) :
    X * (log X)^2 ≤ 36966400 * (log (((S^D).card:ℝ) / S.card))^4 := by
  obtain ⟨t,tp,lo,hi⟩ := fourth_interval big
  have fit : 100*t^2*4^k*(2^t)^4 ≤ D := by
    rw [mul_right_comm _ (4^k)]
    exact_mod_cast (mul_le_mul_of_nonneg_right lo (by positivity : (0:ℝ) ≤ 4^k)).trans room
  have cnt : 2^(t*2^t)*S.card ≤ (S^D).card := by
    exact le_of_not_gt fun h => nv (finite_down_test s tp fit h low).2
  have e : (2:ℝ)^(t*2^t) ≤ ((S^D).card:ℝ) / S.card := by
    apply (le_div_iff₀ (pos_size s)).mpr
    exact_mod_cast cnt
  have h := log_le_log (by positivity) e
  rw [log_pow] at h
  push_cast at h
  refine (fourth_scale big tp hi).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 4) (by norm_num)

/-- A relative bound for a finite-by-soluble group.
Here the depth parameter is formulated in Mathlib's derived series. -/
theorem soluble_growth (s : Alphabet S) (top : gen S = ⊤)
    (low : Finite (Subgroup.derivedSeries G k)) (nv : ¬Group.IsVirtuallyNilpotent G)
    (big : 1600 ≤ X) (room : X * (4:ℝ)^k ≤ D) :
    X * (log X)^2 ≤ 36966400 * (log (((S^D).card:ℝ) / S.card))^4 := by
  have eq (i : ℕ) : derivedAt (gen S) i = Subgroup.derivedSeries G i := by
    induction i with
    | zero => exact top
    | succ i ih => rw [derivedAt,ih]; rfl
  apply growth_derived s _ _ big room
  · rw [eq]
    exact ⟨0,low⟩
  rw [top]
  rintro ⟨K,_,fi,nil⟩
  exact nv ⟨K,nil,fi.finiteIndex⟩

end BGT.Gap.Power
