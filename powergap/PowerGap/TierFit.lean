/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierRepeat

/-! Use a uniform loss per induction step, independent of the number of coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem tier_fit {B M : ℕ} (a : Ready big i h s U J K)
    (prev : Reject b s U J K M (tower t 700000*ε)) (ord : Fintype.card I ≤ M)
    (cap : tower t 700000*ε ≤ blockTrack t i h*tower t 1164960) (p : 0 ≤ ε)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t B) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    (norm : ‖T‖ ≤ 1)
    (fix : InPlace b c s U T ε) :
    ∃ H ∈ L, ‖firstOp Qᗮ.starProjection (T-H)‖^2 ≤ (tower t 582100)⁻¹ := by
  have u : (tower t 5)^(2*t^582400)*ε ≤ tower t 700000*ε := by
    apply mul_le_mul_of_nonneg_right _ p
    refine le_trans ?_ (tower_mono big (by decide : 582406 ≤ 700000))
    unfold tower
    rw [← pow_mul,mul_left_comm,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      (pow_succ' t (5+582400)).symm.le)
  obtain ⟨H,r,w⟩ := tier_repeat b c a prev ord cap stable kill spread captures norm fix p _ u
  refine ⟨H,r,?_⟩
  have j : (2/3:ℝ)^(2*t^582400) ≤ (tower t 582400)⁻¹ := by
    unfold tower
    rw [pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have d := one_div_le_one_div_of_le (tower_pos t 582400)
    (tower_mono big (by decide : 582400 ≤ 1164840))
  rw [one_div,one_div] at d
  have m : 4*tower t 582100 ≤ tower t 582400 := by
    have o : 4 ≤ tower t 582100 := (by norm_num : (4:ℝ) ≤ 80000).trans
      (tower_big big _ (by decide))
    exact (mul_le_mul_of_nonneg_right o (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have x : 4*(tower t 582400)⁻¹ ≤ (tower t 582100)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact m
  have y : ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ (tower t 582100)⁻¹ := by
    linarith only [j,w,d,x]
  exact (pow_le_pow_left₀ (norm_nonneg _) y 2).trans (sq_le
    (inv_nonneg.mpr (tower_pos _ _).le) (inv_le_one_of_one_le₀ (tower_one _ _)))

end Sketch
end BGT.Gap.Power.Rotations
