/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRankBound

/-! At bounded radii use the square. At large radii the integer part of the tenth power accommodates all digit and cyclic lifts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

def witness (R : ℝ) := max 2 ⌊tenth R⌋₊

theorem witness_eq (hr : 1024 ≤ R) : witness R = ⌊tenth R⌋₊ := by
  have p : 0 < R := by linarith
  have a : (2:ℝ) ≤ tenth R := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by unfold tenth; positivity)
    unfold tenth
    rw [← rpow_mul_natCast p.le,show (1/10:ℝ)*(10:ℕ) = 1 by norm_num,rpow_one]
    norm_num
    exact hr
  exact max_eq_right (Nat.le_floor (by simpa))

theorem witness_lt (hr : 2 < R) : (witness R:ℝ) < R := by
  have p : 1 < R := by linarith
  rw [witness,Nat.cast_max,Nat.cast_ofNat]
  exact max_lt hr ((Nat.floor_le (zero_le_one.trans (tenth_one p.le))).trans_lt (tenth_lt p))

structure Ready (α c R : ℝ) : Prop where
  large : 1024 ≤ R
  logR : 1 ≤ log R
  base : log R ≤ 14*log (⌊tenth R⌋₊:ℝ)
  fit : 50*⌊tenth R⌋₊^9 ≤ ⌊R⌋₊
  room : 2*(c*(log R)^α)+1 ≤ tenth R

theorem eventually_ready (hp : 0 < α) :
    ∀ᶠ R : ℝ in atTop, Ready α c R := by
  filter_upwards [eventually_ge_atTop (1024:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually
      (eventually_ge_atTop 51),
    eventually_log_power α (by norm_num : (0:ℝ) < 1/10) (2*c+1)] with R hr hl hd cmp
  change 100 ≤ log R at hl
  change 51 ≤ tenth R at hd
  have hp' : 1 ≤ R := by linarith
  have p : 0 < R := by linarith
  have a := Nat.lt_floor_add_one (tenth R)
  have l : 50 ≤ ⌊tenth R⌋₊ := Nat.le_floor (by push_cast; linarith)
  have positive : 0 < tenth R := by linarith
  have posL : 50 ≤ (⌊tenth R⌋₊:ℝ) := by exact_mod_cast l
  have t := Nat.floor_le positive.le
  refine ⟨hr,by linarith,?_,?_,?_⟩
  · have b : log (tenth R) ≤ log (2*(⌊tenth R⌋₊:ℝ)) :=
      log_le_log positive (by linarith)
    rw [tenth_log hp',log_mul (by norm_num) (by linarith)] at b
    linarith only [b,hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · apply Nat.le_floor
    push_cast
    calc
      _ ≤ (⌊tenth R⌋₊:ℝ)^10 := by
        rw [pow_succ' _ 9]; exact mul_le_mul_of_nonneg_right posL (by positivity)
      _ ≤ (tenth R)^10 := pow_le_pow_left₀ (by positivity) t _
      _ = R := by
        unfold tenth
        rw [← rpow_mul_natCast p.le,show (1/10:ℝ)*(10:ℕ) = 1 by norm_num,rpow_one]
  change (2*c+1)*(log R)^α ≤ tenth R at cmp
  linarith only [cmp,one_le_rpow (by linarith : 1 ≤ log R) hp.le]

end BGT.Gap.Power.Ratio
