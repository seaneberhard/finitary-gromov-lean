/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioSplit
public import PowerGap.RatioOverlap

/-! The fine cell is retained in the kernel. Distinct quotient letters therefore yield disjoint translates, even when the marking size is unbounded. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F]
  {S X E Y : Finset G} {D d w r J M k i n : ℕ} {u v α c b η : ℝ}

variable {A T : Finset G} {α₀ : ℝ} {P : Law G}

theorem log_power (w : ℕ) : log ((2^w:ℕ):ℝ) = w*log 2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem log_image (s : Alphabet S) (t : Alphabet T) (q : G →* F)
    (inside : gen T ≤ q.ker) (inc : S*T ⊆ S^D) (cap : (S^D).card < 2^w*T.card) :
    log (S.image q).card ≤ w*log 2 := by
  have low := (image_kernel q inside (S := S)).trans_lt ((card_le_card inc).trans_lt cap)
  have b : (S.image q).card ≤ 2^w :=
    Nat.le_of_mul_le_mul_right low.le (Finset.card_pos.mpr ⟨1,t.unit⟩)
  rw [← log_power]
  exact log_le_log (pos_size (alpha_image q s)) (by exact_mod_cast b)

omit [DecidableEq G] in
theorem log_dense (s : Alphabet S) (t : Alphabet T)
    (h : S.card ≤ 2^w*T.card) : log S.card ≤ log T.card + w*log 2 := by
  have a := log_le_log (pos_size s) (Nat.cast_le.mpr h)
  rwa [Nat.cast_mul,log_mul (by positivity) (pos_size t).ne',log_power,add_comm] at a

theorem power_sub (h : Overlap S r P) (l : r*i ≤ n) : P.dom^i ⊆ S^n := by
  rw [h.dom,← pow_mul]
  exact pow_subset_pow_right h.letters.unit l

theorem log_dense_power (h : Overlap S r P)
    (sz : P.dom.card ≤ 2^w*T.card) (cap : (S^D).card < 2^k*S.card) (low : k+w ≤ i) :
    (S^D).card < 2^i*T.card := by
  have l := (card_le_card h.sub).trans sz
  have a := cap.trans_le (Nat.mul_le_mul_left _ l)
  rw [← mul_assoc,← pow_add] at a
  exact a.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) low))

end BGT.Gap.Power.Ratio
