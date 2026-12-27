/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGateIndex

/-! The marginal operator bounds persist after compressing the other input. -/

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


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}


variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}


open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}


variable {i j : ↥o}


variable [DecidableEq D₀] {z₀ : Finset D₀}


theorem TwoIndex.project (h : TwoIndex i j) (al : Aligned b₀ z₀ C)
    (flat : SliceFlat (clip Cᗮ ∘ reframe (Sketch.splitAt i.val D₀) b₀ u) a) :
    SliceFlat (h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ u))) a := by
  have sub (g : {l // l ≠ i.val} → D₀) :
      h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ u)) (h.tail D₀ g) =
        Sketch.gate z₀ (g ⟨j.val,h.diff⟩) •
          (clip Cᗮ ∘ reframe (Sketch.splitAt i.val D₀) b₀ u) g := by
    rw [h.masked,one_mask al]
  constructor
  · intro v
    rw [← (h.tail D₀).sum_comp]
    refine le_trans (sum_le_sum fun g _ => ?_) (flat.left v)
    rw [sub,Sketch.gate]
    split
    · rw [one_smul]
    simp
  intro v
  rw [← (h.tail D₀).sum_comp]
  refine le_trans (sum_le_sum fun g _ => ?_) (flat.right v)
  rw [sub,Sketch.gate]
  split
  · rw [one_smul]
  simp


end Front
end BGT.Gap.Power.Rotations
