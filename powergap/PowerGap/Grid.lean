/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Ascent
public import PowerGap.Volume

/-! Optimizing the common digit base gives growth at the scale of the cube
root of X log² X when there is a short subnormal series, with X = R/L. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G} {H : Subgroup G}
  {t L R : ℕ} {X : ℝ}

/-- An integral family of witnesses. The rank threshold is 2^t, the same
as the alphabet size in each independent cyclic direction. -/
theorem grid_growth (chain : ShortChain (S^L) H) (s : Alphabet S)
    (lo : 2 ≤ L) (nv : ¬Virtual H) (tp : 1 ≤ t)
    (room : 50 * t * (2^t)^3 * L ≤ R) :
    2^(t*2^t)*S.card ≤ (S^R).card := by
  by_contra! cap
  have c : (S^R).card < (2^t)^(2^t)*S.card := by rwa [← pow_mul]
  let q := 2^t
  have qp : 0 < q := by unfold q; positivity
  have lp : 1 ≤ L := by omega
  have x : 1 ≤ q*L := Nat.mul_pos qp lp
  have y : q*L ≤ q^2*L := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have z : q^2*L ≤ q^3*L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right qp (by decide))
  have a : q^3*L ≤ t*q^3*L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ tp)
  have b : t*q*L ≤ t*q^3*L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  have u : L*(3*(q-1))*q+1 ≤ 50*t*q^3*L := by
    have e : L*(3*(q-1))*q ≤ L*(3*q)*q := by gcongr; omega
    linarith only [e,x,y,z,a]
  have v : t*q*(2*(L*(24*q^2))+L)+1 ≤ 50*t*q^3*L := by
    linarith only [x,y,z,a,b]
  obtain ⟨_,_,_,_,virt⟩ := ascent chain s lo qp (u.trans room) c (v.trans room) cap
  exact nv virt

theorem grid_interval (big : 400 ≤ X) :
    ∃ t : ℕ, 1 ≤ t ∧ 50 * (t:ℝ) * (2^t:ℝ)^3 ≤ X ∧ X < 800 * (t:ℝ) * (2^t:ℝ)^3 := by
  classical
  let f (n : ℕ) : ℝ := 50 * (n:ℝ) * (2^n:ℝ)^3
  obtain ⟨n,hn⟩ := exists_nat_gt X
  have e : ∃ m : ℕ, X < f m := by
    refine ⟨n, hn.trans_le ?_⟩
    have h : (1:ℝ) ≤ (2^n:ℝ)^3 :=
      one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    unfold f
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]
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
  linarith only [mul_le_mul_of_nonneg_right one (show 0 ≤ (2^t:ℝ)^3 by positivity)]

theorem grid_scale (big : 400 ≤ X) (tp : 1 ≤ t) (hi : X < 800 * (t:ℝ) * (2^t:ℝ)^3) :
    X * (log X)^2 ≤ 1254400 * (((t:ℝ) * 2^t) * log 2)^3 := by
  have xp : 0 < X := by linarith
  have one : (1:ℝ) ≤ t := by exact_mod_cast tp
  have pos : (0:ℝ) < t := by linarith
  have two : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have half : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have k : log 800 ≤ 10 := by
    have e := log_le_log (by norm_num : (0:ℝ) < 800) (show (800:ℝ) ≤ 2^10 by norm_num)
    rw [log_pow] at e
    norm_num at e
    linarith
  have h := log_le_log xp hi.le
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) pos.ne',log_pow,log_pow] at h
  push_cast at h
  have hl : log X ≤ 14*t := by
    linarith [log_le_sub_one_of_pos pos,mul_le_mul_of_nonneg_left two pos.le]
  have hn := log_nonneg (show 1 ≤ X by linarith)
  calc
    _ ≤ 800 * (t:ℝ) * (2^t:ℝ)^3 * (14*t)^2 :=
      mul_le_mul hi.le (pow_le_pow_left₀ hn hl 2) (by positivity) (by positivity)
    _ = 1254400 * (((t:ℝ) * 2^t) * (1/2))^3 := by ring
    _ ≤ _ := by gcongr

/-- A one-ball bound relative to S, valid in an arbitrary ambient group
when H has a series short at L and is not virtually nilpotent. -/
theorem growth_short_series (chain : ShortChain (S^L) H) (s : Alphabet S)
    (lo : 2 ≤ L) (nv : ¬Virtual H) (big : 400 ≤ X) (room : X * L ≤ R) :
    X * (log X)^2 ≤ 1254400 * (log (((S^R).card:ℝ) / S.card))^3 := by
  obtain ⟨t,tp,low,hi⟩ := grid_interval big
  have fit : 50 * t * (2^t)^3 * L ≤ R := by
    exact_mod_cast (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg L)).trans room
  have cnt := grid_growth chain s lo nv tp fit
  have e : (2:ℝ)^(t*2^t) ≤ ((S^R).card:ℝ) / S.card := by
    apply (le_div_iff₀ (pos_size s)).mpr
    exact_mod_cast cnt
  have h := log_le_log (by positivity) e
  rw [log_pow] at h
  push_cast at h
  refine (grid_scale big tp hi).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) (by norm_num)

end BGT.Gap.Power
