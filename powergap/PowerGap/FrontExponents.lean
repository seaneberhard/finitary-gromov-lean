/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRequest

/-! A packing estimate at smaller dimension fits the full length and the independent cardinality scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {Q t u w z r a m : ℕ}

def Prior (Q w z : ℕ) : Prop :=
  ∀ t ≥ Q, ∀ u ≥ t, CoveredProducts (2^(t^w)) (t^3000000) (2^(u^z)) (u^(z+4))

theorem Prior.at_scale (h : Prior Q w z) (big : 4 ≤ t)
    (floor : Q ≤ t) (base : t ≤ u) :
    CoveredProducts (2^(t^(17*w))) (t^51000000) (2^(u^(19*z))) (u^(19*(z+4))) := by
  have d : t^17 ≤ u^19 :=
    (Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have v : CoveredProducts (2^((t^17)^w)) ((t^17)^3000000) (2^((u^19)^z)) ((u^19)^(z+4)) :=
    h _ (floor.trans (Nat.le_self_pow (by decide : 17 ≠ (0:ℕ)) t)) _ d
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul] at v
  exact @v

theorem scale_space (big : 4 ≤ t) (room : 17*w < a) :
    (2^(t^(17*w)))^4 ≤ (2:ℕ)^(t^a) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ big).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) room))

theorem scale_mesh (big : 4 ≤ t) (room : 20 < 17*w) :
    8^(t^20) ≤ (2:ℕ)^(t^(17*w)) := by
  rw [show (8:ℕ)=2^3 by decide,← pow_mul,mul_comm]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ (by omega : 3 ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) room))

theorem scale_price (big : 4 ≤ t) (base : t ≤ u) (save : 19*z+30 ≤ 2*r) :
    (2^(u^(19*z)))^(t^20) ≤ (2:ℕ)^(u^(2*r-10)) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 20)).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

end Front
end BGT.Gap.Power.Rotations
