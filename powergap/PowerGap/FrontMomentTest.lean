/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLawError

/-! Uniform product tests for each field rotation that fixes the captured space pointwise. -/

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



variable {law : Law E} {Q : Submodule ℝ E}

def LeftMoments (law : Law E) (Q : Submodule ℝ E) (J K : E →L[ℝ] E)
    (k : ℕ) (δ : ℝ) : Prop :=
  ∀ V, Admissible Q J K V → ∀ {Ω : Type} [Fintype Ω], Fintype.card Ω ≤ k →
    ∀ z w : Ω → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |law.mean (testProd z w) - law.mean (fun U => testProd z w (V*U))| ≤ δ

theorem FieldData.test_moments (a : FieldData t p s B J K η)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (step : ReductionAt b s B J K Q t (clockAt t η 6) (tower t 22825000)⁻¹)
    (test : law.Compares (relatives s B) η (clockAt t η 4) (clockAt t η 4)) :
    LeftMoments law Q J K (t^13350000) (tower t 22820000)⁻¹ := by
  classical
  intro V v Ω _ ord z w n m
  let D := Fin (finrank ℝ E)
  let F := EuclideanSpace ℝ (Ω → D)
  let c : OrthonormalBasis (Ω → D) ℝ F := EuclideanSpace.basisFun _ _
  apply testProd_displace b c w m
  apply order_invariant b a step c ord _ (mean_norm _ (productAt_bound b c n)) _ v
  intro W hW
  refine (productAt_fixed b c n hW (a.positive 4).le a.room.2.1.le test).trans
    (a.column_error ?_)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact law_columns a.big a.dim ord a.room.2.1.le

theorem law_accuracy (big : 120000000 ≤ t) :
    (tower t 22830000)⁻¹+(tower t 22830000)⁻¹ ≤ (tower t 22825000)⁻¹ := by
  have b : 6000001 ≤ t := by omega
  have g : 2 ≤ tower t 22825000 := le_trans (by norm_num) (tower_big b _ (by decide))
  rw [← two_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right g (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise b (by decide) (by omega)))

end Front
end BGT.Gap.Power.Rotations
