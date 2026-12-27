/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDoubleSingle

/-! Bound a selected purity using a norm estimate tested against an arbitrary row of vectors. -/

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


theorem tile_bound [FiniteDimensional ℝ F] {e : (Ω → D₀) ≃ A₀ × B₀}
    (fit : Cooperates o e) (b : OrthonormalBasis A₀ ℝ F) (p : 0 ≤ a)
    (h : FrameBound (tile e b u) a) :
    purity (splitSet o D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  rw [block_purity (split_cooperates o),← block_purity fit,tile_purity e b]
  exact (raw_sq _).trans ((mul_le_mul_of_nonneg_right (h.op p)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by rw [tile_total]))

theorem vector_cut (fit : Cooperates o e) (p : 0 ≤ a)
    (eq : ∀ i, u i = g (e i).1 (e i).2)
    (test : ∀ v : A₀ → E, ∑ j, (∑ i, ⟪g i j,v i⟫)^2 ≤ a*∑ i, ‖v i‖^2) :
    purity (splitSet o D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  classical
  let b := EuclideanSpace.basisFun A₀ ℝ
  apply tile_bound fit b p
  intro Y
  have h (j) : ⟪tile e b u j,Y⟫ = ∑ i, ⟪g i j,mat Y (b i)⟫ := by
    rw [pair_inner b]
    simp only [tile,pack_at,eq,Equiv.apply_symm_apply]
  simp only [h]
  rw [pair_norm b]
  exact test (fun i => mat Y (b i))

end Front
end BGT.Gap.Power.Rotations
