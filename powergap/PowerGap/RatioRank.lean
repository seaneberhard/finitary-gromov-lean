/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioSeries
public import PowerGap.Ascent

/-! The number of power generators is controlled by the actual relative log-volume. A common set of generators works for every positive integer power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R : ℝ} {L : ℕ}

theorem digits (s : Alphabet S) (lo : 2 ≤ L) (rp : 1 ≤ R) :
    1 ≤ ⌊rel S R / log L⌋₊ + 1 ∧
    ⌊rel S R / log L⌋₊ + 1 ≤ ⌊2*rel S R⌋₊ + 1 ∧
    (S^⌊R⌋₊).card < L^(⌊rel S R / log L⌋₊+1)*S.card := by
  have v := mass_min s (show 1 ≤ ⌊R⌋₊ from Nat.le_floor (by simpa using rp))
  rw [mass_eq s] at v
  have pos : 0 ≤ rel S R := by unfold rel; linarith only [v]
  have t : (2:ℝ) ≤ L := by exact_mod_cast lo
  have ll : 1/2 ≤ log L := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) t,
      Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have lp : 0 < (L:ℝ) := by linarith
  have lg : 0 < log L := by linarith
  refine ⟨Nat.succ_pos _,Nat.add_le_add_right (Nat.floor_mono ?_) _,?_⟩
  · rw [div_le_iff₀ lg]
    nlinarith only [mul_le_mul_of_nonneg_left ll pos]
  have lt := (div_lt_iff₀ lg).mp (Nat.lt_floor_add_one (rel S R / log L))
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,← div_lt_iff₀ (pos_size s)]
  apply (log_lt_log_iff (div_pos (pos_ball s _) (pos_size s)) (by positivity)).mp
  rw [log_pow,Nat.cast_add,Nat.cast_one]
  exact lt

theorem digit_room (lo : 2 ≤ L) (a : r ≤ d) (b : d ≤ L) (c : 50*L^4 ≤ D) :
    L*(3*(L-1))*r+1 ≤ D ∧ d*(2*(L*(24*r^2))+L)+1 ≤ D := by
  have lp : 0 < L := by omega
  have e : L*(3*(L-1))*r ≤ L*(3*L)*L := by gcongr <;> omega
  have f : d*(2*(L*(24*r^2))+L) ≤ L*(2*(L*(24*L^2))+L) := by gcongr; omega
  have q : L^2 ≤ L^3 := Nat.pow_le_pow_right lp (by decide)
  have t : L^3 ≤ L^4 := Nat.pow_le_pow_right lp (by decide)
  have w : 1 ≤ L^4 := Nat.one_le_pow _ _ lp
  constructor <;> linarith only [e,f,q,t,c,w]

theorem rank_of_chain (s : Alphabet S) (lo : 2 ≤ L) (rp : 1 ≤ R)
    (small : ⌊2*rel S R⌋₊+1 ≤ L) (fit : 50*L^4 ≤ ⌊R⌋₊)
    (chain : ShortChain (S^L) (gen S)) :
    PowerRank (gen S) ⌊rel S R/log L⌋₊ ∧ Virtual (gen S) := by
  obtain ⟨r,a,sz⟩ := digits s lo rp
  obtain ⟨b,c⟩ := digit_room lo a small fit
  have two' : (S^⌊R⌋₊).card < 2^(⌊2*rel S R⌋₊+1)*S.card := by
    have p : 0 < (S.card:ℝ) := pos_size s
    have t := count_cap (rel S R)
    rw [rel,Real.exp_log (div_pos (pos_ball s _) p)] at t
    exact_mod_cast (div_lt_iff₀ p).mp t
  obtain ⟨j,lt,_,rank,virt⟩ := ascent chain s lo r b sz c two'
  exact ⟨rank.mono (by omega),virt⟩

end BGT.Gap.Power.Ratio
