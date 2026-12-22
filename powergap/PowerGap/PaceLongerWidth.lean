/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaceRankBlock
public import PowerGap.PilotPrelude

/-! A fixed reserve in the schedule pays for the longer auxiliary selection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Pace
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t u v d i j q : ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s y : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {ρ : ℝ}
variable [DecidableEq (Rot F)]

theorem reserved_precision (big : 6000001 ≤ t) (last : i+t^384000 < stageCount t) :
    16*(outer big).δ i ≤ (tower t 1010500)⁻¹ := by
  let z := tower t 627050
  have zp : 0 < z := tower_pos _ _
  have g : 48*tower t 1010500 ≤ z^(t^384000) := by
    have x : 48 ≤ tower t 1010500 := (by norm_num : (48:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    refine (mul_le_mul_of_nonneg_right x (tower_pos _ _).le).trans ?_
    rw [← sq]
    have zt : z^(t^384000) = tower t 1011050 := by
      unfold z tower;rw [← pow_mul,← pow_add]
    rw [zt]
    exact tower_raise big (by decide) (by omega)
  change 16*gap (reservedStages t) z i ≤ _
  rw [gap,← one_div,← mul_div_assoc,div_le_div_iff₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _),one_mul]
  calc
    _ = z^i*(48*tower t 1010500) := by ring
    _ ≤ z^i*z^(t^384000) := mul_le_mul_of_nonneg_left g (by positivity)
    _ ≤ z^(reservedStages t+2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (tower_one _ _) (by unfold reservedStages;omega)

theorem reserved_width (big : 6000001 ≤ t) (last : i+t^384000 < stageCount t) (qp : 0 < q)
    (less : v^134224 ≤ t^1010500) :
    2*(4*(q:ℝ)*(outer big).δ i+(((2^(t^2117975):ℕ):ℝ)^100)⁻¹) ≤
      q*(↑(2^(v^134224):ℕ):ℝ)⁻¹ := by
  have x := reserved_precision big last
  have y : 4*((((2^(t^2117975):ℕ):ℝ)^100)⁻¹) ≤ (tower t 1010500)⁻¹ := by
    have p : 4 ≤ tower t 1010500 := (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    rw [Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_inv,← one_div]
    change 4/(tower t 2117975)^100 ≤ _
    rw [div_le_div_iff₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right p (tower_pos _ _).le).trans
      ((sq _).symm.le.trans ((tower_raise big (by decide : 1010500 < 2117975) (by omega)).trans
        (le_self_pow₀ (tower_one _ _) (by decide))))
  have pos := (inv_pos.mpr (tower_pos t 1010500)).le
  have ql : 1 ≤ (q:ℝ) := by exact_mod_cast qp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_anti₀
    (by positivity : 0 < (↑(2^(v^134224):ℕ):ℝ))
    (show (↑(2^(v^134224):ℕ):ℝ) ≤ tower t 1010500 by
      rw [Nat.cast_pow,Nat.cast_ofNat];exact pow_le_pow_right₀ (by norm_num) less)) (Nat.cast_nonneg q))
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg q),y,
    mul_le_mul_of_nonneg_right ql pos]

omit [Finite I] [FiniteDimensional ℝ F] in
theorem pressure_saved (big : 6000001 ≤ t) (last : i+t^384000 < stageCount t)
    (ctrl : Pressure big i s A 4) (qp : 0 < q) (le : 2*q ≤ 2^(v^282107))
    (less : v^134224 ≤ t^1010500) (span : v^282107 ≤ t^2117975) (cap : t^5118004 ≤ v^681769) :
    Cap s A q (2^(v^681769)) (q*(↑(2^(v^134224):ℕ):ℝ)⁻¹) := by
  intro w h sep
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) cap)
  apply ctrl q (le.trans (Nat.pow_le_pow_right (by decide) span)) w h
  intro X hx Y hy ne
  exact (reserved_width big last qp less).trans_lt (sep X hx Y hy ne)

end Sketch
end BGT.Gap.Power.Rotations.Pace
end
