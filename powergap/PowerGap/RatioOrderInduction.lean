/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioOrderScale

/-! Short orders force coverage. The induction is on absolute cardinality, although each comparison uses a relative hypothesis. The return uses only a displacement cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {R α₀ β : ℝ} {L o : ℕ}

variable {H K U : Subgroup G} {a h : ℕ} {x y t : G}

set_option exponentiation.threshold 25000000

theorem order_cover {c₀ : ℝ} (full : Full α c₀) (p : 51/25 ≤ α) (up : α ≤ 3)
    (cp : 0 < c) (small : c ≤ c₀) (cost : c ≤ price 100 α (10^10))
    (op : 0 < o) (s : Alphabet S) (dp : 2 ≤ D) (big : orderStart c ≤ log D)
    (size : mass S D ≤ c*(log D)^α)
    (ord : ShortOrders (S^D) o) (lim : o^3 ≤ D^2) : ∀ x ∈ gen S, x ∈ S^D := by
  induction eq : (S^D).card using Nat.strong_induction_on generalizing S D with
  | ind n ih =>
    by_cases miss : ∀ x ∈ gen S, x ∈ S^(D/2)
    · exact fun x hx => s.pad (miss x hx) (by omega)
    have esc : ∃ x ∈ S^(D/2+1), x ∉ S^(D/2) :=
      Finset.not_subset.mp fun h => miss (Squared.stable_ball s h)
    obtain ⟨m,k,e,L,j,h⟩ := order_parameters p up cp cost dp big
    obtain ⟨E,alph,back,num,cap⟩ := h.ball_return s size esc
    obtain ⟨ld,price⟩ := order_long p cp dp h.long
    have sub := back.trans (pow_subset_pow_right s.unit (by omega : D/2 ≤ D))
    have lt := (card_le_card back).trans_lt (strict_card s (by omega : D/2 < D) miss)
    have growth := log_le_log (by exact_mod_cast (by omega : 0 < D)) (Nat.cast_le.mpr ld)
    have lower := ih _ (lt.trans_eq eq) alph (dp.trans ld) (big.trans growth)
      (cap.trans price) (fun x hx => ord x (sub hx)) (lim.trans (Nat.pow_le_pow_left ld 2)) rfl
    have bound : rel S D ≤ c₀*(log D)^α := by
      rw [mass_eq s] at size
      rw [rel,Nat.floor_natCast]
      apply le_trans _ (mul_le_mul_of_nonneg_right small (rpow_nonneg (log_natCast_nonneg D) α))
      linarith only [size]
    have chain := (full (by linarith : 0 < α) le_rfl (by exact_mod_cast dp) S s bound).chain
    have fit := h.fit_orders lim
    have a : witness D ≤ D :=
      (Nat.le_mul_of_pos_right _ op).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos L)).trans
        ((Nat.le_add_right _ _).trans fit))
    exact relative_diameter s chain (fun x hx => ord x (s.pad hx a)) op fit num
      (fun x hx => back (lower x hx))

end BGT.Gap.Power.Ratio
