/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontClipComm

/-! One full reframe gives the motion of the screened tensor with the original number of inputs. -/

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


variable [FiniteDimensional ℝ F]

theorem motion_regroup (b₀ : OrthonormalBasis D₀ ℝ E) (u : (Ω → D₀) → E)
    (V : Rot E) (k : Ω) (c : OrthonormalBasis ({l // l ≠ k} → D₀) ℝ F) :
    motion b₀ u V = ‖slice (Sketch.splitAt k D₀) b₀ c u -
      congrIsometry (congrIsometry V V) (liftRot b₀ c V) (slice (Sketch.splitAt k D₀) b₀ c u)‖ := by
  unfold motion
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((displacement b₀ (rowBasis Ω D₀) u V).trans (slice_displacement k b₀ c u V).symm)

theorem motion_mask (al : Aligned b₀ z₀ C) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (V : Rot E) (k : Ω) (c : OrthonormalBasis ({l // l ≠ k} → D₀) ℝ F) :
    motion b₀ (screened z₀ {k} (Cᗮ.starProjection ∘ u)) V ≤
      motion b₀ u V + 2*commError C.starProjection V := by
  have p : ‖pack c (reframe (Sketch.splitAt k D₀) b₀ u)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,pack_norm,reframe_total]
    exact en
  rw [motion_regroup b₀ _ V k c,motion_regroup b₀ u V k c,slice,one_mask al,
    first_packed,slice]
  refine (front_error _ (clip_norm _) _ _ _ _).trans (add_le_add le_rfl ?_)
  exact (mul_le_of_le_one_right (commError_nonneg _ _) p).trans (clip_comm C V)


end Front
end BGT.Gap.Power.Rotations
