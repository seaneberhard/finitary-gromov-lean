/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSlotCov

/-! One-slot partial traces for arbitrary finite decompositions, in any basis of the remaining slots. -/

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


def Decomposes (S : G →L[ℝ] G) (u : Finset Ω) (h : Ω → G) :=
  ∀ x y, ⟪S x,y⟫ = ∑ i ∈ u, ⟪h i,x⟫*⟪h i,y⟫

def Factors (j : E → F → G) (h : Ω → G) (w : Ω → (E →L[ℝ] F)) :=
  ∀ i x y, ⟪h i,j x y⟫ = ⟪w i x,y⟫

theorem Decomposes.partial_trace {ι : Type} [Fintype ι] (d : Decomposes S u h)
    (link : Factors j h w) (b : OrthonormalBasis ι ℝ F) (x y : E) :
    ⟪slotCov u w x,y⟫ = ∑ r, ⟪S (j x (b r)),j y (b r)⟫ := by
  simp only [slot_inner,d _ _,link _ _ _]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← b.sum_inner_mul_inner (w i x) (w i y)]
  exact sum_congr rfl fun _ _ => by rw [real_inner_comm (w i y)]


end Front
end BGT.Gap.Power.Rotations
