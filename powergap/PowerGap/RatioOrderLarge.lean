/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioOrderRange

/-! Transferring the induction to a range of subballs under the same volume hypothesis. All thresholds precede all quantifiers over groups and alphabets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

def OrderTest (α c R : ℝ) : Prop :=
  ∀ {β : ℝ}, 0 < β → β ≤ α →
    ∀ {K : Type} [Group K] [DecidableEq K] (X : Finset K), Alphabet X →
      rel X R ≤ c*(log R)^β → ∀ {D o : ℕ}, OrderRange R D o →
        ShortOrders (X^D) o → ∀ x ∈ gen X, x ∈ X^D

theorem Full.returns {c₀ : ℝ} (h : Full α c₀) (p : 51/25 ≤ α) (up : α ≤ 3)
    (cp : 0 < c) (small : c ≤ c₀) (cost : c ≤ price 100 α (10^10)) :
    ∃ a > 0, ∀ᶠ R : ℝ in atTop, OrderTest α a R := by
  let a := c*(1/20:ℝ)^α/2
  have ap : 0 < a := by unfold a; positivity
  have hp : 0 < α := by linarith
  refine ⟨a,ap,?_⟩
  have large := ((tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (100/a))
  filter_upwards [large,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (20*orderStart c))),
    fresh_room (by norm_num : (0:ℝ) < 1/10) (by norm_num : (3:ℝ)/32 < 1/10),
    eventually_ge_atTop (2:ℝ)] with R lg logR room hr
  change 100/a ≤ (log R)^α at lg
  have lo := (le_max_left _ _).trans logR
  have hi := (le_max_right _ _).trans logR
  have nn : 0 ≤ log R := by linarith
  have spare : 100 ≤ a*(log R)^α := by
    rw [mul_comm]
    exact (div_le_iff₀ ap).mp lg
  intro β _ le K _ _ X s cap D o range ord
  obtain ⟨low,lim⟩ := range.bounds hr room
  obtain ⟨q,qp,qo,_⟩ := ord 1 (one_mem_pow s.unit)
  have v : rel X R ≤ a*(log R)^α := cap.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le lo le) ap.le)
  have u : mass X D ≤ c*(log D)^α := by
    refine (mass_mono s (Nat.le_floor range.2.1)).trans ?_
    have t : (1/20:ℝ)*log R ≤ log D := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) t hp.le) cp.le)
    rw [mass_eq s,Real.mul_rpow (by norm_num) nn]
    change 100 + rel X R ≤ _
    unfold a at spare v
    linarith only [spare,v]
  exact order_cover h p up cp small cost (qp.trans_le qo) s range.1
    (by linarith only [low,hi]) u ord lim

end BGT.Gap.Power.Ratio
