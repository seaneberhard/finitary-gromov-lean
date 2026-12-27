/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProjectionCost

/-! On the insertion subspace the first-slot restriction has very small norm. -/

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


variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}


omit [Nonempty D₀] [DecidableEq D₀] in
theorem FieldData.insertion_cap (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^13350000) (rank : finrank ℝ P ≤ t^53935000)
    (h : T₀ ∈ inserts b₀ c₀ J K) :
    ‖firstOp P.starProjection T₀‖ ≤ (1/64)*‖T₀‖ := by
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨b,x⟩ := z.insertion_cost ord
  have w := insertion_rank b₀ c₀ z.units d b P T₀ h
  have a := z.rank_ratio rank
  have dp : 0 < (finrank ℝ E:ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ dp
  refine w.trans ?_
  have l : (4*(finrank ℝ P:ℝ)+Fintype.card (Ω × UnitIndex J K))*2 ≤
      (finrank ℝ E:ℝ)*(1/64:ℝ)^2 := by linarith only [x,a,dp]
  rw [mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right l (sq_nonneg _)

omit [Nonempty D₀] [DecidableEq D₀] in
theorem FieldData.insertion_angle (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^13350000) (rank : finrank ℝ P ≤ t^53935000)
    (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) :
    Angled (inserts b₀ c₀ J K) (firstSpace P F) := by
  intro T h
  rw [first_space_apply]
  exact (z.insertion_cap ord rank h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem FieldData.projection_cap (z : FieldData t p s B J K η)
    (rank : finrank ℝ P ≤ t^53935000)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100) :
    ‖firstOp P.starProjection T₀‖ ≤ 1/64 := by
  have a := z.rank_ratio rank
  have dp : 0 < (finrank ℝ E:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt z.high)
  rw [marginal_norm] at flat
  apply le_of_sq_le_sq ((pow_le_pow_left₀ (norm_nonneg _) (first_rank P T₀) 2).trans ?_)
    (by norm_num)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  apply le_of_mul_le_mul_left _ dp
  linarith only [a,dp,mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg (finrank ℝ P))]


end Front
end BGT.Gap.Power.Rotations
