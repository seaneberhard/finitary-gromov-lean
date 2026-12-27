/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontResidualScale

/-! The amount of time between cuts dominates the changes of all the reduced matrices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


def testScale (t : ℕ) := tower t 1000

theorem FieldData.test_room (z : FieldData t p s B J K η) :
    80000 ≤ testScale t ∧ (finrank ℝ E:ℝ) ≤ testScale t ∧
      (testScale t)^12 ≤ rankStep t ∧
      4*(tower t 22830000)⁻¹ ≤ (testScale t ^ 12)⁻¹ ∧
      4*(8*t^53935000) ≤ finrank ℝ E := by
  have a := z.big
  have b : 6000001 ≤ t := by omega
  have tp := z.room.1
  have big : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  refine ⟨big,?_,tower_raise b (by decide) (by omega),?_,?_⟩
  · have e : t^58260000 ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    unfold testScale tower
    exact_mod_cast z.dim.trans (e.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (1000:ℕ)))))
  · have e : testScale t ^ 13 ≤ tower t 22830000 := tower_raise b (by decide) (by omega)
    have x : 4 ≤ testScale t ^ 1 := by rw [pow_one]; linarith
    have f := one_div_le_one_div_of_le (show 0 < testScale t ^ 13 by positivity) e
    rw [one_div,one_div] at f
    exact (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 4)).trans
      (pay_inv ap x (by decide))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 4*8 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right tp (by decide)).trans z.high.le))


end Front
end BGT.Gap.Power.Rotations
