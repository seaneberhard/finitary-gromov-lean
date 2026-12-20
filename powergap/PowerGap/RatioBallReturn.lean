/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioGeometric

/-! The displacement cell alone produces a smaller return ball. Its subgroup need not be normal and no rotation or detection argument is used at this step. -/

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

open Wave
include h

theorem wide_cost : m*k + e*4003*(2*j+4) ≤ L := by
  have a := Nat.mul_le_mul_right (2*j+4) (Nat.mul_le_mul_left e (by decide : 4003 ≤ 8400))
  exact (Nat.add_le_add_left (a.trans (Nat.le_add_right _ _)) (m*k)).trans h.fine_size

theorem ball_return (s : Alphabet S) (b : mass S R ≤ H)
    (esc : ∃ x ∈ S^(R/2+1), x ∉ S^(R/2)) :
    ∃ E : Finset G, Alphabet E ∧ E^(L^1000003970) ⊆ S^(R/2) ∧
      (S^R).card < 2^L*E.card ∧ mass E (L^1000003970) ≤ (1+allowance)*H := by
  obtain ⟨r,rp,P,o⟩ := h.overlap s b
  obtain ⟨W,⟨V⟩⟩ := h.estimate o rp b esc
  have pl : r ≤ L := by have := h.init_size; omega
  have lp := h.posL
  obtain ⟨E,alph,sub,sz,disp⟩ := V.wide (by positivity) (h.net 4003 4001 (by decide))
  have price := (log_dense s alph ((card_le_card o.sub).trans sz)).trans
    (add_le_add_right h.dense _)
  have within : E ⊆ P.dom^(2*L^999999997) := sub.trans
    (pow_subset_pow_right W.unit (Nat.le_mul_of_pos_right _ (pow_pos h.lp _)))
  have energy : ((L^1000003970:ℕ):ℝ)*((L:ℝ)^4000)⁻¹ < len V.F.v := by
    by_contra! bad
    have z : ((L^1000003970:ℕ):ℝ) ≤ ((2*L^1000003970+1:ℕ):ℝ) :=
      Nat.cast_le.mpr (by omega)
    have u := bad.trans (mul_le_mul_of_nonneg_right z (by positivity))
    linarith only [V.F.norm_lower,h.return_cost,mul_le_mul_of_nonneg_right u V.O.dp]
  have back := (V.F.return_ball within (by positivity) (fun g hg =>
    (disp g hg).trans h.tiny) energy).trans (power_sub o (h.base_room pl))
  refine ⟨E,alph,back,log_dense_power o sz (h.cap_bit s b) h.wide_cost,?_⟩
  have v : Power.volume E (L^1000003970) ≤ Power.volume S R :=
    log_le_log (pos_ball alph _) (Nat.cast_le.mpr (card_le_card
      (back.trans (pow_subset_pow_right s.unit (by omega : R/2 ≤ R)))))
  unfold mass at b ⊢
  unfold allowance
  linarith only [b,v,price]

end Parameters

end BGT.Gap.Power.Ratio
