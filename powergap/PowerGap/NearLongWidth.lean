/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankBlock

/-! A fixed reserve in the schedule pays for the longer auxiliary selection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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

theorem intermediate_precision (big : 6000001 ≤ t) (last : i+t^725041 < stageCount t) :
    16*(outer big).δ i ≤ (tower t 1483655)⁻¹ := by
  let z := tower t 758615
  have zp : 0 < z := tower_pos _ _
  have g : 48*tower t 1483655 ≤ z^(t^725041) := by
    have x : 48 ≤ tower t 1483655 := (by norm_num : (48:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    refine (mul_le_mul_of_nonneg_right x (tower_pos _ _).le).trans ?_
    rw [← sq]
    have zt : z^(t^725041) = tower t 1483656 := by
      unfold z tower;rw [← pow_mul,← pow_add]
    rw [zt]
    exact tower_raise big (by decide) (by omega)
  change 16*gap (reservedStages t) z i ≤ _
  rw [gap,← one_div,← mul_div_assoc,div_le_div_iff₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _),one_mul]
  calc
    _ = z^i*(48*tower t 1483655) := by ring
    _ ≤ z^i*z^(t^725041) := mul_le_mul_of_nonneg_left g (by positivity)
    _ ≤ z^(reservedStages t+2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (tower_one _ _) (by unfold reservedStages;omega)

theorem intermediate_width (big : 6000001 ≤ t) (last : i+t^725041 < stageCount t) (qp : 0 < q)
    (less : v^751963 ≤ t^1483655) :
    2*(4*(q:ℝ)*(outer big).δ i+(((2^(t^1506575):ℕ):ℝ)^100)⁻¹) ≤
      q*(↑(2^(v^751963):ℕ):ℝ)⁻¹ := by
  have x := intermediate_precision big last
  have y : 4*((((2^(t^1506575):ℕ):ℝ)^100)⁻¹) ≤ (tower t 1483655)⁻¹ := by
    have p : 4 ≤ tower t 1483655 := (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    rw [Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_inv,← one_div]
    change 4/(tower t 1506575)^100 ≤ _
    rw [div_le_div_iff₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right p (tower_pos _ _).le).trans
      ((sq _).symm.le.trans ((tower_raise big (by decide : 1483655 < 1506575) (by omega)).trans
        (le_self_pow₀ (tower_one _ _) (by decide))))
  have pos := (inv_pos.mpr (tower_pos t 1483655)).le
  have ql : 1 ≤ (q:ℝ) := by exact_mod_cast qp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_anti₀
    (by positivity : 0 < (↑(2^(v^751963):ℕ):ℝ))
    (show (↑(2^(v^751963):ℕ):ℝ) ≤ tower t 1483655 by
      rw [Nat.cast_pow,Nat.cast_ofNat];exact pow_le_pow_right₀ (by norm_num) less)) (Nat.cast_nonneg q))
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg q),y,
    mul_le_mul_of_nonneg_right ql pos]

omit [Finite I] [FiniteDimensional ℝ F] in
theorem intermediate_saved (big : 6000001 ≤ t) (last : i+t^725041 < stageCount t)
    (ctrl : Pressure big i s A 4) (qp : 0 < q) (le : 2*q ≤ 2^(t^1506575))
    (less : v^751963 ≤ t^1483655) (cap : t^4506604 ≤ v^2284092) :
    Cap s A q (2^(v^2284092)) (q*(↑(2^(v^751963):ℕ):ℝ)⁻¹) := by
  intro w h sep
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) cap)
  apply ctrl q le w h
  intro X hx Y hy ne
  exact (intermediate_width big last qp less).trans_lt (sep X hx Y hy ne)

end Sketch
end BGT.Gap.Power.Rotations
