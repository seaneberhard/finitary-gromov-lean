/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioSquare

/-! Taking seven powers of the witness radius for each digit gives a uniform factor two in the bound for the number of power generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

theorem rel_nn (s : Alphabet S) (rp : 1 ≤ R) : 0 ≤ rel S R := by
  have a := mass_min s (show 1 ≤ ⌊R⌋₊ from Nat.le_floor (by simpa))
  rw [mass_eq s] at a
  unfold rel
  linarith only [a]

theorem large_rank (s : Alphabet S) (lo : 2 ≤ L) (rp : 1 < R)
    (logL : log R ≤ 14*log L) (d : ⌊2*rel S R⌋₊+1 ≤ L)
    (fit : 50*L^9 ≤ ⌊R⌋₊) (chain : ShortChain (S^L) (gen S)) :
    PowerRank (gen S) ⌊2*rel S R/log R⌋₊ ∧ Virtual (gen S) := by
  have lp : 0 < L := by omega
  have big := lo.trans (Nat.le_self_pow (by decide : 7 ≠ 0) L)
  obtain ⟨r,a,sz⟩ := digits s big rp.le
  have first : L*(3*(L^7-1))*(⌊rel S R / log ((L^7:ℕ):ℝ)⌋₊+1)+1 ≤ ⌊R⌋₊ := by
    have f : L*(3*(L^7-1))*(⌊rel S R / log ((L^7:ℕ):ℝ)⌋₊+1) ≤ L*(3*L^7)*L :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) (a.trans d)
    have p : 0 < L^9 := by positivity
    linarith only [f,p,fit]
  have c := (digit_room lo a d
    ((Nat.mul_le_mul_left 50 (Nat.pow_le_pow_right lp (by decide : 4 ≤ 9))).trans fit)).2
  have two' : (S^⌊R⌋₊).card < 2^(⌊2*rel S R⌋₊+1)*S.card := by
    have p : 0 < (S.card:ℝ) := pos_size s
    have t := count_cap (rel S R)
    rw [rel,Real.exp_log (div_pos (pos_ball s _) p)] at t
    exact_mod_cast (div_lt_iff₀ p).mp t
  obtain ⟨j,lt,_,rank,virt⟩ := ascent chain s lo r first sz c two'
  refine ⟨rank.mono ((Nat.le_of_lt_succ lt).trans (Nat.floor_mono ?_)),virt⟩
  have lr := Real.log_pos rp
  have hl : 0 < log (L:ℝ) := by linarith
  rw [Nat.cast_pow,log_pow,div_le_div_iff₀ (by positivity) lr]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left logL (rel_nn s rp.le)]

theorem by_two (s : Alphabet S) (rp : 2 ≤ R) (cap : rel S R < 1/4) :
    (∀ x ∈ gen S, x ∈ S^2) ∧ PowerRank (gen S) ⌊2*rel S R/log R⌋₊ ∧ Virtual (gen S) := by
  have short := small_cover s rp cap
  have fin : Finite (gen S) := Finite.of_injective
    (fun x : gen S => (⟨x.val,short x x.property⟩ : ↥(S^2)))
    (fun _ _ h => Subtype.ext (congrArg (fun y : ↥(S^2) => y.val) h))
  exact ⟨short,(rank_finite fin).mono (Nat.zero_le _),virtual_finite fin⟩

end BGT.Gap.Power.Ratio
