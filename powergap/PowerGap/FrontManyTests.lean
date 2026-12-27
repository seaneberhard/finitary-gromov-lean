/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSmallTests

/-! All reduced covariances up to the growing cutoff pass the existing contraction tests. -/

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


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}


open CutGram
variable [DecidableEq Ω]


variable [Finite I]

theorem Selected.many_tests (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    {X : (Ω → D₀) → ℝ} (norm : energy X ≤ 1)
    (mov : ∀ V ∈ relatives u B, 4*energy (fun x => X x - turn b₀ V X x) ≤
      (tower t 20 * rankTime t k η i)^2) :
    Tested b₀ J K z₀ (t^4) (tower t 10)⁻¹ X := by
  intro S g j
  let c := EuclideanSpace.basisFun (S ⊕ S → D₀) ℝ
  have size : Fintype.card (S ⊕ S) ≤ t^100000 := by
    have t₀ := z.big
    rw [Fintype.card_sum,Fintype.card_coe]
    have g₁ : S.card + S.card ≤ t * t^4 := by
      rw [← two_mul]
      exact Nat.mul_le_mul (by omega) g
    rw [← pow_succ'] at g₁
    exact g₁.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have a : ‖vector c (reduced S X)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [vector_size,one_pow]
    exact reduced_small norm S
  have w (V) (v : V ∈ relatives u B) :
      ‖vector c (reduced S X)-liftRot b₀ c V (vector c (reduced S X))‖ ≤
        tower t 20 * rankTime t k η i := by
    apply le_of_sq_le_sq _ (mul_nonneg (tower_pos _ _).le (d.time_cost z (by omega)).1)
    rw [vector_motion]
    exact (reduced_motion _ _ norm S).trans (mov V v)
  have e := d.masked_bound z stop ext fix al size (.inl j) c _ a w
  rw [purity_eq_energy]
  simpa only [vector_at,reduced_shadow] using e


end Front
end BGT.Gap.Power.Rotations
