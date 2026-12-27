/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTileBound

/-! The complementary purity is controlled by the norm of scalar combinations of those same rows. -/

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


omit [Fintype D₀] [Fintype A₀] [Fintype B₀] in
theorem reverse_frame (fit : Cooperates o e) :
    Cooperates oᶜ (e.trans (Equiv.prodComm _ _)) := by
  intro x y
  change exchange oᶜ x y = e.symm ((e x).1,(e y).2)
  rw [← fit y x]
  funext i
  by_cases h : i ∈ o <;> simp [exchange,h]

theorem scalar_cut (fit : Cooperates o e) (p : 0 ≤ a)
    (eq : ∀ i, u i = g (e i).1 (e i).2)
    (test : ∀ f : A₀ → ℝ, ∑ j, ‖∑ i, f i • g i j‖^2 ≤ a*∑ i, f i^2) :
    purity (splitSet oᶜ D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  classical
  let b := EuclideanSpace.basisFun B₀ ℝ
  apply tile_bound (reverse_frame fit) b p
  apply FrameBound.of_sum p
  intro f
  rw [pair_norm b]
  have m (i j) : mat (tile (e.trans (Equiv.prodComm _ _)) b u i) (b j) = g i j := by
    rw [tile,pack_at]
    change u (e.symm (i,j)) = g i j
    rw [eq,Equiv.apply_symm_apply]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,m]
  exact test f

end Front
end BGT.Gap.Power.Rotations
