/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioOrderInduction

/-! The local-order test holds on a range of subballs. At the tenth power of the original radius, orders through R to the one-sixteenth suffice. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

def OrderRange (R : ℝ) (D o : ℕ) : Prop :=
  2 ≤ D ∧ (D:ℝ) ≤ R ∧
    ((log R ≤ 20*log D ∧ o^3 ≤ D^2) ∨ (D = witness R ∧ (o:ℝ) ≤ R^(1/16:ℝ)))

theorem OrderRange.tenth_power (hr : 2 ≤ R) (h : (o:ℝ) ≤ R^(1/16:ℝ)) :
    OrderRange R (witness R) o := by
  have a : (witness R:ℝ) ≤ R := by
    rw [witness,Nat.cast_max,Nat.cast_ofNat]
    have p : 1 ≤ R := by linarith
    exact max_le hr ((Nat.floor_le (zero_le_one.trans (tenth_one p))).trans (tenth_le p))
  exact ⟨le_max_left _ _,a,Or.inr ⟨rfl,h⟩⟩

theorem OrderRange.bounds (test : OrderRange R D o) (hr : 2 ≤ R)
    (low : 4*exp ((3/32)*log R) ≤ (⌊tenth R⌋₊:ℝ)) :
    log R ≤ 20*log D ∧ o^3 ≤ D^2 := by
  rcases test.2.2 with b|⟨eq,small⟩
  · exact b
  have pos : 0 < R := by linarith
  have a : exp ((3/32)*log R) ≤ D := by
    have t : (⌊tenth R⌋₊:ℝ) ≤ D :=
      Nat.cast_le.mpr (eq ▸ le_max_right _ _)
    linarith only [low,t,Real.exp_pos ((3/32)*log R)]
  have b := (Real.le_log_iff_exp_le ((exp_pos _).trans_le a)).mpr a
  refine ⟨by linarith only [b,Real.log_natCast_nonneg D],?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) small 3).trans
  apply (log_le_log_iff (by positivity) (by have := (exp_pos _).trans_le a; positivity)).mp
  rw [log_pow,log_pow,log_rpow pos]
  push_cast
  linarith only [b]

end BGT.Gap.Power.Ratio
