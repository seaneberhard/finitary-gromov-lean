/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSlotMove

/-! Taking a partial trace costs at most the dimension of the remaining slots in operator norm. -/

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


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable [FiniteDimensional ℝ F] {Ω : Type}
    {w : Ω → (E →L[ℝ] F)} {u v : Finset Ω} {x y : E}


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {S : G →L[ℝ] G} {h : Ω → G} {j : E → F → G}


theorem Decomposes.slot_fixed (d : Decomposes S u h) (link : Factors j h w)
    (length : ∀ x y, ‖j x y‖ = ‖x‖*‖y‖) (U : Rot E) (V : Rot F) (L : Rot G)
    (action : ∀ x y, j (U x) (V y) = L (j x y)) (fix : commError S L ≤ ε) :
    commError (slotCov u w) U ≤ (finrank ℝ F:ℝ)*ε := by
  let b := stdOrthonormalBasis ℝ F
  have ep := (commError_nonneg _ _).trans fix
  apply move_of_test (by positivity)
  intro x y
  rw [d.partial_trace link (b.map V),d.partial_trace link b x y,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (finrank ℝ F), ε*‖x‖*‖y‖ := by
      apply sum_le_sum
      intro i _
      rw [OrthonormalBasis.map_apply,action,action]
      refine (move_test fix _ _).trans_eq ?_
      rw [length,length,b.orthonormal.norm_eq_one,mul_one,mul_one]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring


end Front
end BGT.Gap.Power.Rotations
