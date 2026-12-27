/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairCost

/-! The exponential tolerance for the two-slot covariance leaves room for the spectral cut. -/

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


variable {t : ℕ} {d a m h θ : ℝ}

def pairScale (t : ℕ) := tower t 100

theorem pair_room (big : 120000000 ≤ t) :
    80000 ≤ pairScale t ∧ power t 58260000 ≤ pairScale t ∧
      (pairScale t)^11 ≤ testScale t := by
  have b : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  refine ⟨tower_big b _ (by decide),?_,tower_raise b (by decide) (by omega)⟩
  have e : t^58260000 ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold power pairScale tower
  exact_mod_cast e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (100:ℕ))))

theorem pair_budget (big : 80000 ≤ a) (dim : d ≤ a) (hi : a^11 ≤ m)
    (price : 0 < h) (room : h ≤ d) (time : 0 ≤ θ) :
    d*(a*θ) ≤ m^4*θ ∧ (d^2)^2*(((a^5)⁻¹)⁻¹*(a*θ)) ≤ a^10*θ ∧
      4*(a^10*θ) ≤ m*θ ∧ d^2*(a^5)⁻¹ ≤ h⁻¹ := by
  have one : 1 ≤ a := by linarith
  have ap : 0 < a := by linarith
  have low : a ≤ m := (le_self_pow₀ one (by decide : 11 ≠ (0:ℕ))).trans hi
  have p := price.trans_le room
  have am := room.trans dim
  rw [inv_inv]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ time
    exact (mul_le_mul dim low ap.le (by linarith)).trans
      ((mul_le_mul_of_nonneg_right low (by linarith)).trans
        ((sq m).symm.le.trans (pow_le_pow_right₀ (one.trans low) (by decide))))
  · calc
      _ ≤ (a^2)^2*(a^5*(a*θ)) := by gcongr
      _ = _ := by ring
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (by linarith : 4 ≤ a)
      (by positivity : 0 ≤ a^10)).trans ((pow_succ' a 10).symm.le.trans hi)) time
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) price,one_mul]
  calc
    _ ≤ a^2*a := by gcongr
    _ = a^3 := by ring
    _ ≤ a^5 := pow_le_pow_right₀ one (by decide)


end Front
end BGT.Gap.Power.Rotations
