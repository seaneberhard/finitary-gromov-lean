/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioOrderRoom

/-! At every sufficiently large integer radius the analytic return and its price can be used with the full relative theorem at the very same radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

open Fractional

def orderStart (c : ℝ) := max (startAt 100 (10^10)) (max 1 (10^7/c))

theorem order_parameters (p : 51/25 ≤ α) (up : α ≤ 3)
    (cp : 0 < c) (cost : c ≤ price 100 α (10^10))
    (dp : 2 ≤ D) (big : orderStart c ≤ log D) :
    ∃ m k e L j, Parameters D m k e L j (c*(log D)^α) := by
  have lo := (le_max_left _ _).trans big
  have hi := (le_max_right _ _).trans big
  have logD := (le_max_left _ _).trans hi
  have pos : 0 ≤ log D := by linarith
  have floor := (div_le_iff₀ cp).mp ((le_max_right _ _).trans hi)
  have pay : 10^7*log D ≤ c*(log D)^α := by
    have f : (log D)^2 ≤ (log D)^α := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le logD (by push_cast; linarith)
    linarith only [mul_le_mul_of_nonneg_left f cp.le,mul_le_mul_of_nonneg_right floor pos]
  have vp : 0 ≤ α-1 := by linarith
  obtain ⟨i,l,u⟩ := select_scale (M := 100) le_rfl (by norm_num : (1:ℝ) ≤ 10^10)
    vp pos lo le_rfl
  rw [show 1+(α-1) = α by ring] at u
  have h := (mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg pos α)).trans_lt u
  exact ⟨level 100 i,weight (α-1) i,parameters (by omega) (level_high i le_rfl)
    (Fractional.positive vp i) (weight_count le_rfl (by linarith)) l pay h⟩

theorem order_long (p : 51/25 ≤ α) (cp : 0 < c)
    (dp : 2 ≤ D) (long : 4*exp (increase*log D) ≤ d) :
    D ≤ d ∧ (1+allowance)*(c*(log D)^α) ≤ c*(log d)^α := by
  have pos : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have a : 1 ≤ increase := by norm_num [increase]
  have l := Real.log_natCast_nonneg D
  have m : log D ≤ increase*log D := le_mul_of_one_le_left l a
  have e : exp (increase*log D) ≤ d := by
    linarith only [long,exp_pos (increase*log D)]
  have z := Real.exp_pos _ |>.trans_le e
  have n := (Real.le_log_iff_exp_le z).mpr e
  refine ⟨Nat.cast_le (α := ℝ) |>.mp ((Real.log_le_log_iff pos z).mp (m.trans n)),?_⟩
  exact (pay l cp.le a (pay_return p)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (l.trans m) n (by linarith)) cp.le)

end BGT.Gap.Power.Ratio
