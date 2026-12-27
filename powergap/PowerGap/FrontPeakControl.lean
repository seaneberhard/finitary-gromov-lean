/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakTest

/-! Control every vector outside a common exceptional space by an approximately preserved marginal. -/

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


variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}


theorem peak_control (c : Covariance W) (fixed : Fixed s A₀ W ε)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ τ)
    (capture : ∀ H : Submodule ℝ E, finrank ℝ H ≤ n → Fixed s A₀ H.starProjection τ →
      ∀ y ∈ Cᗮ, ‖H.starProjection y‖ ≤ δ*‖y‖) (x : E) (hx : x ∈ Cᗮ) :
    ⟪W x,x⟫ ≤ (θ+(finrank ℝ E:ℝ)*g+δ^2)*‖x‖^2 := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,bd⟩ := diag_data c d
  obtain ⟨u,sz,sep,lo⟩ := cut_top gp pos pay nn tr
  rw [Fintype.card_fin] at lo
  have stable : Fixed s A₀ (axis f u).starProjection τ := by
    intro i hi
    have h := d.cut (X:=op (A₀ i)) sep gp (fixed i hi)
    rw [Fintype.card_fin] at h
    exact h.trans fit
  have e := capture (axis f u) ((axis_rank _ _).le.trans sz) stable _ hx
  refine (cut_bound d lo (by positivity) bd x).trans ?_
  rw [add_mul (_+_) (δ^2),← mul_pow]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) e _)


end Front
end BGT.Gap.Power.Rotations
