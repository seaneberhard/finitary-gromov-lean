/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierRange
public import PowerGap.GramTarget

/-! Control of the sample padding at an admissible order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

omit [DecidableEq I] in
theorem tier_pad (big : 6000001 ≤ t) {D : Type} [Fintype D] [Nonempty D] {M : Type}
    [Fintype M] [Nonempty M] (ord : Fintype.card I ≤ t^l) (rg : TierRange l m k u a)
    (dim : t^k ≤ Fintype.card D) :
    (Fintype.card I:ℝ)*(2 / Fintype.card (M × (WalshBits D → Bool))) ≤ 1/2 := by
  have x := rg.order
  have y := rg.dim
  have a : 4*Fintype.card I ≤ Fintype.card (M × (WalshBits D → Bool)) := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ((pow_succ' t l).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by omega : l+1 ≤ k)).trans (dim.trans
        ((bits_fit _).le.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  have g : (4:ℝ)*Fintype.card I ≤ Fintype.card (M × (WalshBits D → Bool)) := by exact_mod_cast a
  linarith only [g]


end CutGram

end Sketch
end BGT.Gap.Power.Rotations
