/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNoHarmonic

/-! A small projection between two subspaces gives a controlled decomposition in their sum. -/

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


variable {x y w : E} {G : Submodule ℝ E} {R₀ : Rot E}


def Angled (P Q : Submodule ℝ E) : Prop :=
  ∀ x ∈ P, ‖Q.starProjection x‖ ≤ (1/4)*‖x‖

theorem Angled.divide (a : Angled P Q) (h : w ∈ P ⊔ Q) :
    ∃ x ∈ P, ∃ y ∈ Q, x+y = w ∧ ‖x‖ ≤ 3*‖w‖ ∧ ‖y‖ ≤ 2*‖w‖ := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp h
  have f := Q.norm_starProjection_apply_le (x+y)
  rw [map_add,starProjection_eq_self_iff.mpr hy] at f
  have g := norm_sub_le (Q.starProjection x + y) (Q.starProjection x)
  rw [add_sub_cancel_left] at g
  have k := norm_sub_le (x+y) y
  rw [add_sub_cancel_right] at k
  refine ⟨x,hx,y,hy,rfl,?_⟩
  constructor <;> linarith only [g,f,k,a x hx,norm_nonneg (x+y)]

theorem proj_inner_bound (G : Submodule ℝ E) (x y : E) (hy : y ∈ G) :
    ⟪x,y⟫ ≤ ‖G.starProjection x‖*‖y‖ := by
  have g := G.starProjection_inner_eq_zero x y hy
  rw [inner_sub_left] at g
  rw [sub_eq_zero.mp g]
  exact real_inner_le_norm _ _

theorem Angled.total (a : Angled P Q) (x : E) :
    ‖(P ⊔ Q).starProjection x‖ ≤ 3*‖P.starProjection x‖+2*‖Q.starProjection x‖ := by
  let V := P ⊔ Q
  let w := V.starProjection x
  have m : w ∈ V := proj_mem _ _
  rcases eq_or_ne ‖w‖ 0 with z|z
  · change ‖w‖ ≤ _
    rw [z]
    positivity
  obtain ⟨y,hy,u,hu,e,l,r⟩ := a.divide m
  have id : ⟪x,w⟫ = ‖w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp (by rw [← inner_sub_left];exact V.starProjection_inner_eq_zero x w m)
  have p := mul_le_mul_of_nonneg_left l (norm_nonneg (P.starProjection x))
  have q := mul_le_mul_of_nonneg_left r (norm_nonneg (Q.starProjection x))
  have f := add_le_add ((proj_inner_bound P x y hy).trans p) ((proj_inner_bound Q x u hu).trans q)
  rw [← inner_add_right,e,id] at f
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm z))
  change ‖w‖*‖w‖ ≤ _
  linarith only [f]


end Front
end BGT.Gap.Power.Rotations
