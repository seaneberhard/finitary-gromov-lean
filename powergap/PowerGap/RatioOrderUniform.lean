/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioOrderLarge

/-! One coefficient for the series, virtual nilpotence, the power rank, and the local-order criterion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

def Complete (α c : ℝ) : Prop := Full α c ∧ ∀ {R : ℝ}, 2 ≤ R → OrderTest α c R

theorem Full.complete {c₀ : ℝ} (h : Full α c₀) (p : 51/25 ≤ α) (up : α ≤ 3)
    (cp : 0 < c₀) : ∃ c > 0, Complete α c := by
  have a := price_pos (α := α) (M := 100) le_rfl (by norm_num : (1:ℝ) ≤ 10^10)
  obtain ⟨b,bp,test⟩ := h.returns p up (lt_min cp a) (min_le_left _ _) (min_le_right _ _)
  obtain ⟨R₀,good⟩ := eventually_atTop.mp test
  obtain ⟨c,pos,le,low⟩ := trim (α := α) (lt_min cp bp) R₀
  refine ⟨c,pos,?_,?_⟩
  · intro β bp lim R hr G _ _ S s cap
    exact h bp lim hr S s (cap.trans (mul_le_mul_of_nonneg_right
      (le.trans (min_le_left _ _)) (Real.rpow_nonneg (log_nonneg (by linarith)) _)))
  intro R hr β hp lim G _ _ S s cap D o range ord
  rcases le_or_gt R₀ R with l|l
  · exact good R l hp lim S s (cap.trans (mul_le_mul_of_nonneg_right
      (le.trans (min_le_right _ _)) (Real.rpow_nonneg (log_nonneg (by linarith)) _))) range ord
  have all := small_cover s hr (cap.trans_lt (low β hp lim R hr l))
  exact fun x hx => s.pad (all x hx) range.1

end BGT.Gap.Power.Ratio
