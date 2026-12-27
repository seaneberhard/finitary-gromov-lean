/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPositiveCut

/-! Cut a positive covariance into a low-mass remainder and a small nearly invariant subspace of its range. -/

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


theorem packet_cut (c : Covariance W) (fixed : Fixed s A₀ W ε)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ σ) :
    ∃ (L : Submodule ℝ E) (u : Finset (Fin (finrank ℝ E))) (y : Fin (finrank ℝ E) → E),
      finrank ℝ L ≤ n ∧ L ≤ W.toLinearMap.range ∧ Fixed s A₀ L.starProjection σ ∧
      Decomposes W univ y ∧ (∑ i, ‖y i‖^2 ≤ 1) ∧ (∀ i ∈ u, y i ∈ L) ∧
      ‖vec (W-packet u y)‖^2 ≤ θ+(finrank ℝ E:ℝ)*g := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,_⟩ := diag_data c d
  obtain ⟨u,sz,sep,hi,lo⟩ := cut_positive gp pos pay nn tr
  rw [Fintype.card_fin] at lo
  refine ⟨axis f u,u,weighted f l,(axis_rank _ _).le.trans sz,?_,?_,decomp_diag d nn,
    ?_,?_,packet_low d nn lo (by positivity) tr⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi'⟩,rfl⟩
    refine ⟨(l i)⁻¹ • f i,?_⟩
    change W _ = f i
    rw [map_smul,d.eval,inv_smul_smul₀ (pos.trans (hi _ hi')).ne']
  · intro i hi'
    have h := d.cut (X:=op (A₀ i)) sep gp (fixed i hi')
    rw [Fintype.card_fin] at h
    exact h.trans fit
  · simp only [weighted_norm f nn]
    exact tr
  intro i h
  exact (axis f u).smul_mem _ (subset_span ⟨(⟨i,h⟩:u),rfl⟩)


end Front
end BGT.Gap.Power.Rotations
