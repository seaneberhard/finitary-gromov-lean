/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioRankBound

/-! Extending a uniform eventual bound down to radius two with one common coefficient for the whole interval of exponents. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

theorem trim (cp : 0 < c) (R₀ : ℝ) :
    ∃ d > (0:ℝ), d ≤ c ∧ ∀ β : ℝ, 0 < β → β ≤ α →
      ∀ R : ℝ, 2 ≤ R → R < R₀ → d*(log R)^β < 1/4 := by
  let M := max R₀ 1
  have large : 1 ≤ M := le_max_right _ _
  have pos : 0 < M := zero_lt_one.trans_le large
  let d := min c (1/(8*M^α))
  have dp : 0 < d := by unfold d; positivity
  refine ⟨d,dp,min_le_left _ _,?_⟩
  intro β bp le R rp small
  have lo : 1 ≤ R := by linarith
  have a : log R ≤ M :=
    (log_le_sub_one_of_pos (by linarith : 0 < R)).trans
      ((by linarith : R-1 ≤ R₀).trans (le_max_left _ _))
  have b := (Real.rpow_le_rpow (log_nonneg lo) a bp.le).trans
    (Real.rpow_le_rpow_of_exponent_le large le)
  calc
    _ ≤ (1/(8*M^α))*M^α := mul_le_mul (min_le_right _ _) b
      (Real.rpow_nonneg (log_nonneg lo) _) (by positivity)
    _ = 1/8 := by have : 0 < M^α := by positivity
                  field_simp
    _ < _ := by norm_num

end BGT.Gap.Power.Ratio
