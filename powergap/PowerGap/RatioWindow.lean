/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioTraceCost
public import PowerGap.RatioRadius

/-! The marking is uniformly thickened before the walk starts. Passing to its powers preserves the relative volume bound in the finite window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

open BGT.Walks
variable {G : Type} [Group G] [DecidableEq G]
  {S : Finset G} {P : Law G} {N : ℕ}

namespace Parameters
variable (h : Parameters R m k e L j H)

include h

theorem cap_bit (s : Alphabet S) (b : mass S R ≤ H) :
    (S^R).card < 2^(m*k)*S.card := by
  have t := (mass_iff s (v := H-100)).mp (by linarith only [b] : mass S R ≤ 100+(H-100))
  have strict : exp (H-100) < ((2^(m*k):ℕ):ℝ) := by
    apply (lt_log_iff_exp_lt (by positivity)).mp
    rw [log_power]
    linarith only [h.upper]
  have a := t.trans_lt (mul_lt_mul_of_pos_right strict (pos_size s))
  exact_mod_cast a

theorem overlap (s : Alphabet S) (b : mass S R ≤ H) :
    ∃ r ≤ 2*(m*k), ∃ P, Overlap S r P := by
  have le : L ≤ R := by
    refine le_trans ?_ h.within
    apply Nat.le_self_pow; omega
  exact short_overlap s ((card_le_card
    (pow_subset_pow_right s.unit (h.init_size.trans le))).trans_lt (h.cap_bit s b))

omit h in
theorem cap_test (v : Overlap S r P) (b : mass S R ≤ H) (len : r*N ≤ R) :
    ((P.dom^N).card:ℝ) ≤ P.dom.card * exp H := by
  have vol : ((S^R).card:ℝ) ≤ exp H * S.card :=
    (mass_iff v.letters).mp (by linarith only [b])
  have up := (Nat.cast_le.mpr (card_le_card (power_sub v len)) :
    ((P.dom^N).card:ℝ) ≤ (S^R).card)
  rw [mul_comm]
  exact (up.trans vol).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card v.sub)) (exp_pos _).le)

theorem cap_wave (v : Overlap S r P) (b : mass S R ≤ H) (len : r*N ≤ R) :
    (P.dom^N).card < 2^(m*k)*P.dom.card :=
  ((card_le_card (power_sub v len)).trans_lt (h.cap_bit v.letters b)).trans_le
    (Nat.mul_le_mul_left _ (card_le_card v.sub))

omit h in
theorem out (v : Overlap S r P) (span : r*(2*N) ≤ R/2)
    (esc : ∃ x ∈ S^(R/2+1), x ∉ S^(R/2)) :
    ∃ x ∈ P.dom^(2*N+1), x ∉ P.dom^(2*N) := by
  obtain ⟨x,hx,miss⟩ := esc
  apply Finset.not_subset.mp
  intro stable
  exact miss (power_sub v span
    (Squared.stable_ball v.alpha stable x (gen_mono v.sub (word hx))))

end Parameters

end BGT.Gap.Power.Ratio
