/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WalshTags
public import PowerGap.TurnArray

/-! Recording and perturbation bounds for the repeated lists. Only the perturbation uses their full size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

variable {q : Finset D} {f : D → L → Bool} [Nonempty M] [DecidableEq M]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option exponentiation.threshold 1200000

variable {t a m d : ℕ}

theorem walsh_card (M D : Type) [Fintype M] [Fintype D] [Nonempty D]
    (dim : Fintype.card D ≤ t^300000) (bound : Fintype.card M ≤ t^300000) :
    Fintype.card (M × (WalshBits D → Bool)) ≤ t^300000 * (2*t^300000) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul bound ((bits_small D).trans (Nat.mul_le_mul_left _ dim))

theorem walsh_cost (big : 600001 ≤ t) (size : m ≤ t^300000 * (2*t^300000))
    (dim : d ≤ t^300000) :
    (m:ℝ)*(d*(2*(tower t 9)⁻¹)) ≤ (tower t 6)⁻¹ := by
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have x := strong_dim big (le_refl (t^300000)) 6 (by decide)
  have y := strong_dim big dim 6 (by decide)
  have l : 2 ≤ tower t 6 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 6 (by decide))
  have u : (m:ℝ) ≤ (↑(t^300000 : ℕ):ℝ) * (2*↑(t^300000 : ℕ)) := by exact_mod_cast size
  refine le_trans ?_ (tower_raise big (by decide : 6 < 9) (by omega : 6 ≤ t))
  have v := u.trans (mul_le_mul x (mul_le_mul l x (by positivity) (tower_pos _ _).le)
    (by positivity) (tower_pos _ _).le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul v y
    (by positivity) (by positivity)) l (by norm_num) (by positivity)) (tower_pos _ _).le).trans ?_
  exact le_of_eq (by ring)

theorem walsh_fee (big : 600001 ≤ t) (u : m ≤ t^215340) (v : a ≤ t^215340) :
    (t^9+3)*((m+a)*d) ≤ d*t^215369 := by
  have p : t^9+3 ≤ t^10 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  rw [← mul_assoc,mul_comm _ d]
  apply Nat.mul_le_mul_left
  have k : m+a ≤ t^215341 :=
    (Nat.add_le_add u v).trans (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul p k).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Sketch
end BGT.Gap.Power.Rotations
