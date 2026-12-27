/- Lean proofs for the group growth gap, adapted 26 December 2026 from PowerGap.PathTransfer.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FrontOrderMotion

/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Front
open Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 400000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t q : ℕ} {μ : ℝ} {p : ℕ} {η : ℝ} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem order_cycles (big : 6000001 ≤ t) :
    (tower t 5)^(4*t^22825000) ≤ tower t 22830000 := by
  have d : 4*t^22825000 ≤ t^22825001 := by
    rw [pow_succ' t 22825000]
    exact Nat.mul_le_mul_right _ (by omega)
  exact tensor_power big d (by decide)

theorem order_exact (big : 6000001 ≤ t) (dim : q ≤ t^13350000) :
    orderLoss t q (4*t^22825000) ≤ (tower t 22820000)⁻¹ := by
  have a : (5/6:ℝ)^(4*t^22825000) ≤ (tower t 22825000)⁻¹ := by
    rw [tower,pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have f := tensor_power (a := 5) (c := 22820000) big dim (by decide)
  have w : 2 ≤ tower t 22820000 := le_trans (by norm_num) (tower_big big _ (by decide))
  rw [orderLoss]
  refine (mul_le_mul f (add_le_add le_rfl a) (by have := tower_pos t 22825000; positivity)
    (tower_pos _ _).le).trans ?_
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (tower_pos _ _).le)
    (tower_pos _ _).le).trans (by rw [← sq,← pow_succ]; exact tower_raise big (by decide) (by omega))


end Front
end BGT.Gap.Power.Rotations
