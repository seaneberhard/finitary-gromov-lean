/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTraceBand

/-! A spectral band carrying positive covariance eigenvalues remains in the supported subspace. -/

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


variable {L : Type} [Fintype L] {f : OrthonormalBasis L ℝ E} {w : L → ℝ}
    {u : Finset L} {θ : ℝ} {Ω : Type} [Fintype Ω] {x : Ω → E}

theorem band_rank (d : Diagonal f (mat (raw x)) w)
    (sub : ∀ j, x j ∈ Pᗮ) (pos : 0 < θ) (hi : ∀ i ∈ u, θ < w i) :
    axis f u ≤ Pᗮ := by
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have h : mat (raw x) (f i) ∈ Pᗮ := by
    rw [raw_at]
    exact Pᗮ.sum_mem fun j _ => Pᗮ.smul_mem _ (sub j)
  rw [d.eval] at h
  have a := Pᗮ.smul_mem (w i)⁻¹ h
  rwa [inv_smul_smul₀ (pos.trans (hi _ i.prop)).ne'] at a

theorem band_spread {L₀ : ℕ}
    {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {w : Fin (finrank ℝ E) → ℝ}
    {u : Finset (Fin (finrank ℝ E))}
    (d : Diagonal f (mat (raw x)) w) (nn : ∀ i, 0 ≤ w i)
    (mass : 1/2 ≤ ∑ j, ‖x j‖^2)
    (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (limit : (r:ℝ)*θ ≤ 1/8) (few : u.card ≤ L₀)
    (flat : (L₀:ℝ)*‖mat (raw x)‖ ≤ 1/8) :
    Spread r (mat (raw x)) := by
  intro g v h
  have a := trace_band d p lo nn g v
  have e := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (norm_nonneg _)).trans flat)
  simp only [diag_entry d] at e
  have k := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) p).trans limit
  have t := raw_total x g
  rw [← sum_add_sum_compl v] at t
  linarith only [t,mass,a,e,k]

end Front
end BGT.Gap.Power.Rotations
