/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMixCut

/-! The three operator estimates for an array after mixing its columns. -/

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


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}


structure SliceFlat (z : A₀ → E ⊗[ℝ] E) (a : ℝ) : Prop where
  left : ∀ u, ∑ i, ‖adjoint (mat (z i)) u‖^2 ≤ a*‖u‖^2
  right : ∀ u, ∑ i, ‖mat (z i) u‖^2 ≤ a*‖u‖^2

structure TripleFlat (z : A₀ → E ⊗[ℝ] E) (a : ℝ) : Prop extends SliceFlat z a where
  pos : 0 ≤ a
  joint : FrameBound z a

theorem Mixing.slots (h : Mixing x c y) (p : 0 ≤ a) (bound : SliceFlat x a)
    (g : Across x a) : TripleFlat y a := by
  refine ⟨⟨fun u => ?_,fun u => ?_⟩,p,h.frame p g⟩
  · refine le_trans (mixture_mono (x:=fun i => adjoint (mat (x i)) u)
      (y:=fun j => adjoint (mat (y j)) u) h.weights ?_) (bound.left u)
    intro j k
    simp [h.formula,map_sum,map_smul,_root_.sum_apply]
  refine le_trans (mixture_mono (x:=fun i => mat (x i) u)
    (y:=fun j => mat (y j) u) h.weights ?_) (bound.right u)
  intro j k
  simp only [h.formula,map_sum,map_smul,_root_.sum_apply,smul_apply]

end Front
end BGT.Gap.Power.Rotations
