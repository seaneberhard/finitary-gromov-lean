/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PathMotion

/-! A single precision allowance covers the full tensor expansion. Its exponent is linear in the moment order up to fixed powers of the base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct

set_option exponentiation.threshold 25000000

variable {A D E : Type} [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis D ℝ E) {Q : Submodule ℝ E} {V : Rot E}
  {t i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem path_ready (big : 6000001 ≤ t) {ε : ℝ}
    (p : 0 ≤ ε) (use : ε ≤ blockTrack t i h*tower t 1164950) :
    (tower t 5)^(4*t^1164840)*ε ≤ blockTrack t i h*tower t 1164959 := by
  have d : 4*t^1164840 ≤ t^1164841 := by
    rw [pow_succ' t 1164840]
    exact Nat.mul_le_mul_right _ (by omega)
  have k := tensor_power (a := 5) (c := 1164950) big d (by decide)
  have l := (block_δ big i).le.trans (block_base big i h)
  refine (mul_le_mul k use p (tower_pos _ _).le).trans ?_
  rw [mul_left_comm,← sq]
  exact mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) l

theorem path_exact (big : 6000001 ≤ t) (dim : q ≤ t^1164730) :
    pathLoss t q (4*t^1164840) ≤ (tower t 1164810)⁻¹ := by
  have a : (5/6:ℝ)^(4*t^1164840) ≤ (tower t 1164840)⁻¹ := by
    rw [tower,pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have f := tensor_power (a := 5) (c := 1164810) big dim (by decide)
  have w : 2 ≤ tower t 1164810 := le_trans (by norm_num) (tower_big big _ (by decide))
  rw [pathLoss]
  refine (mul_le_mul f (add_le_add le_rfl a) (by have := tower_pos t 1164840; positivity)
    (tower_pos _ _).le).trans ?_
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (tower_pos _ _).le)
    (tower_pos _ _).le).trans (by rw [← sq,← pow_succ]; exact tower_raise big (by decide) (by omega))

theorem path_invariance [Finite A] (a : Ready big i h s U J K) (prep : Prepared b a)
    (captures : Captures (relatives s U) id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 1164960) (tower t 1164840)⁻¹ Q)
    {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OrthonormalBasis (I → D) ℝ F) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (X : F) (n : ‖X‖ ≤ 1)
    (fix : ∀ W ∈ relatives s U, ‖X - liftRot b c W X‖ ≤ blockTrack t i h*tower t 1164950)
    (v : Admissible Q J K V) :
    ‖X - liftRot b c V X‖ ≤ (tower t 1164810)⁻¹ := by
  have ep := mul_nonneg ((block_δ big i).le.trans (block_base big i h)) (tower_pos t 1164950).le
  exact (path_move b a prep captures v ord c le_rfl _ X n _ ep
    (path_ready big ep le_rfl) fix).trans (path_exact big (ord.trans (moment_order_le big _)))

end Sketch
end BGT.Gap.Power.Rotations
