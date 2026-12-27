/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRawMap

/-! The Walsh mask on one input and the output is precisely the two-slot projection. -/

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


open CutGram
variable {Ω D₀ : Type} [Fintype Ω] [Fintype D₀] [DecidableEq Ω] [DecidableEq D₀]
    {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ : Finset D₀}
    {J K : E →L[ℝ] E}


omit [DecidableEq D₀] [Fintype Ω] in
theorem reframe_rows_off (support : ∀ i, x i ∈ Pᗮ) (b₀ : OrthonormalBasis D₀ ℝ E)
    (a : Ω) (y : {i // i ≠ a} → D₀) :
    Pᗮ.starProjection * mat (reframe (Sketch.splitAt a D₀) b₀ x y) =
      mat (reframe (Sketch.splitAt a D₀) b₀ x y) := by
  ext z
  change Pᗮ.starProjection (mat (reframe (Sketch.splitAt a D₀) b₀ x y) z) = _
  rw [← b₀.sum_repr' z]
  simp only [map_sum,map_smul,reframe,pack_at,starProjection_eq_self_iff.mpr (support _)]

omit [Fintype Ω] in
theorem one_mask (al : Aligned b₀ z₀ C) (x : (Ω → D₀) → E) (a : Ω) :
    reframe (Sketch.splitAt a D₀) b₀ (screened z₀ {a} (Cᗮ.starProjection ∘ x)) =
      clip Cᗮ ∘ reframe (Sketch.splitAt a D₀) b₀ x := by
  funext y
  rw [Function.comp_apply,← rebuild b₀ (clip _ _)]
  unfold reframe
  apply congrArg (pack b₀)
  funext i
  have l : (Sketch.splitAt a D₀).symm (i,y) a = i :=
    congrArg Prod.fst ((Sketch.splitAt a D₀).apply_symm_apply (i,y))
  rw [clip_apply,mat_vec]
  change _ = Cᗮ.starProjection (mat (pack b₀ _) (Cᗮ.starProjection (b₀ i)))
  rw [al i,map_smul,pack_at,map_smul,screened,walshMask,prod_singleton,l]
  rfl

theorem one_purity (al : Aligned b₀ z₀ C) (x : (Ω → D₀) → E) (a : Ω) :
    purity (splitSet {a} D₀) (screened z₀ {a} (Cᗮ.starProjection ∘ x)) =
      ‖vec (clip Cᗮ * mat (raw (reframe (Sketch.splitAt a D₀) b₀ x)) * clip Cᗮ)‖^2 := by
  rw [block_purity (split_cooperates {a}),← block_purity (single_cooperates a),
    purity_eq _ b₀,one_mask al,raw_clip]

end Front
end BGT.Gap.Power.Rotations
