/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignSums

/-! The uniform sign directions lie on the sphere. Against any fixed sign direction their second moment is one over the dimension and their fourth moment is at most three over the dimension squared. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open InnerProductSpace
variable {D : Type} [Fintype D] [Nonempty D]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (b : OrthonormalBasis D ℝ X)
  (u v : D → Bool)

def signDirection (v : D → Bool) := (√(Fintype.card D:ℝ))⁻¹ • ∑ i, signAt v i • b i

omit [Nonempty D] in
theorem sign_inner :
    ⟪signDirection b u,signDirection b v⟫ = dotSign u v/(Fintype.card D:ℝ) := by
  classical
  have p (i : D) : ⟪b i,∑ j, signAt v j • b j⟫ = signAt v i := by
    simp [inner_sum,real_inner_smul_right,OrthonormalBasis.inner_eq_ite]
  rw [signDirection,signDirection,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← sq,inv_pow,Real.sq_sqrt (by positivity),sum_inner]
  simp only [real_inner_smul_left,p,dotSign,div_eq_inv_mul]

theorem sign_unit : ‖signDirection b u‖ = 1 := by
  have m := sign_inner b u u
  rw [real_inner_self_eq_norm_sq] at m
  have p : (Fintype.card D:ℝ) ≠ 0 := by positivity
  simp only [dotSign,sign_sq,sum_const,nsmul_eq_mul,mul_one,card_univ,div_self p] at m
  exact (sq_eq_one_iff.mp m).resolve_right (by linarith only [norm_nonneg (signDirection b u)])

variable [DecidableEq D]

theorem direction_second :
    (univ.expect fun v => ⟪signDirection b u,signDirection b v⟫^2) =
      (Fintype.card D:ℝ)⁻¹ := by
  classical
  simp only [sign_inner,div_pow,← expect_div,sign_second]
  have p : (Fintype.card D:ℝ) ≠ 0 := by positivity
  field_simp

theorem direction_fourth :
    (univ.expect fun v => ⟪signDirection b u,signDirection b v⟫^4) ≤
      3*((Fintype.card D:ℝ)⁻¹)^2 := by
  classical
  simp only [sign_inner,div_pow,← expect_div,sign_fourth]
  have p : 0 < (Fintype.card D:ℝ) := by positivity
  field_simp
  linarith

theorem direction_average {V : ℝ} :
    (univ.expect fun v =>
      ⟪signDirection b u,signDirection b v⟫^4+(⟪signDirection b u,signDirection b v⟫^2/2)*V) ≤
      3*((Fintype.card D:ℝ)⁻¹)^2+((Fintype.card D:ℝ)⁻¹/2)*V := by
  rw [expect_add_distrib,← expect_mul,← expect_div,direction_second]
  exact add_le_add (direction_fourth _ _) le_rfl

end Sketch
end BGT.Gap.Power.Rotations
