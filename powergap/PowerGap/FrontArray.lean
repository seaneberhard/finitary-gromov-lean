/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWideSpread

/-! A basis-independent displacement test for the joint rotation of all the array slots. -/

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


variable {D : Finset (Rot E)}

abbrev rowBasis (Ω D₀ : Type) [Fintype Ω] [Fintype D₀] [DecidableEq Ω] [DecidableEq D₀] :=
  EuclideanSpace.basisFun (Ω → D₀) ℝ

def motion (b₀ : OrthonormalBasis D₀ ℝ E) (x : (Ω → D₀) → E) (U : Rot E) :=
  ‖pack (rowBasis Ω D₀) x - rotateFirst b₀ (rowBasis Ω D₀) U (pack (rowBasis Ω D₀) x)‖

def Steady (D : Finset (Rot E)) (b₀ : OrthonormalBasis D₀ ℝ E) (x : (Ω → D₀) → E)
    (δ : ℝ) := ∀ U ∈ D, 2*motion b₀ x U ≤ δ

omit [FiniteDimensional ℝ E] in
theorem Steady.relax (h : Steady D b₀ x δ) (e : δ ≤ ε) : Steady D b₀ x ε :=
  fun V hv => (h V hv).trans e

theorem Steady.tracks (h : Steady D b₀ x δ) (U : Rot E) (hu : U ∈ D) :
    TracksTest b₀ x U δ := tracked b₀ (rowBasis Ω D₀) x U (h U hu)

theorem Steady.first (h : Steady D b₀ x δ) (en : ∑ j, ‖x j‖^2 ≤ 1) :
    Fixed D id (mat (raw x)) δ := by
  have m : moves D id x δ :=
    ⟨EuclideanSpace ℝ (Ω → D₀),inferInstance,inferInstance,inferInstance,rowBasis Ω D₀,
      fun V hv => ⟨liftRot b₀ (rowBasis Ω D₀) V,h V hv⟩⟩
  exact m.comm en

theorem Steady.pairs (h : Steady D b₀ x δ) (j : Ω) :
    moves D (fun U => congrIsometry U U) (reframe (Sketch.splitAt j D₀) b₀ x) δ :=
  regroup_moves b₀ (rowBasis Ω D₀) D h j

theorem Steady.twin (h : Steady D b₀ x δ) (en : ∑ j, ‖x j‖^2 ≤ 1) (o : Finset Ω) :
    Steady D b₀ (twinRows b₀ o x) (2*δ) := by
  intro U hu
  exact mul_le_mul_of_nonneg_left ((twin_motion b₀ o x (rowBasis Ω D₀)
    (rowBasis (Twin o) D₀) U en).trans (h U hu)) (by norm_num)

end Front
end BGT.Gap.Power.Rotations
