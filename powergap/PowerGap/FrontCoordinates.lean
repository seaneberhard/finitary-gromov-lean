/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontInsertionCap

/-! Read an abstract tensor in any fixed orthonormal coordinates of the tail. -/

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


def readRows (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F)
    (l : Ω → D₀) := mat X (c₀ l)

omit [DecidableEq D₀] [Nonempty D₀]
    [DecidableEq (Rot E)] in
theorem read_energy (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F) : ∑ l, ‖readRows c₀ X l‖^2 = ‖X‖^2 := (pair_norm c₀ X).symm

omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem read_cov (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : E ⊗[ℝ] F) :
    mat (raw (readRows c₀ X)) = marginal X := by
  rw [← pack_cov c₀]
  exact congrArg marginal (rebuild c₀ X)

omit [Nonempty D₀] in
theorem read_steady (move : InPlace b₀ c₀ u B T₀ ε) :
    Steady (relatives u B) b₀ (readRows c₀ T₀) (2*ε) := by
  intro V hv
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (move V hv)) (by norm_num)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have r : pack c₀ (readRows c₀ T₀) = T₀ := rebuild c₀ T₀
  unfold motion
  rw [displacement,← displacement b₀ c₀,r]


end Front
end BGT.Gap.Power.Rotations
