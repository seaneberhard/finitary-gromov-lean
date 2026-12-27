/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWideRank

/-! Bound the trace on an arbitrary coordinate plane by the large eigenvalues and the cutoff. -/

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
    {u : Finset L} {θ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem band_quad (d : Diagonal f W w) (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (x : E) :
    ⟪W x,x⟫ ≤ θ*‖x‖^2 + ∑ i ∈ u, w i * ⟪f i,x⟫^2 := by
  classical
  rw [eval_quad d,norm_quad f,← sum_add_sum_compl u,← sum_add_sum_compl u
    (fun i => θ * ⟪f i,x⟫^2)]
  have h := sum_le_sum (s:=uᶜ) fun i hi => mul_le_mul_of_nonneg_right
    (lo i (mem_compl.mp hi)) (sq_nonneg ⟪f i,x⟫)
  linarith only [h,sum_nonneg (s:=u) (fun i _ => mul_nonneg p (sq_nonneg ⟪f i,x⟫))]

omit [FiniteDimensional ℝ E] in
theorem trace_band (d : Diagonal f W w) (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (nn : ∀ i, 0 ≤ w i) (g : OrthonormalBasis L ℝ E) (v : Finset L) :
    ∑ j ∈ v, ⟪W (g j),g j⟫ ≤ v.card*θ + ∑ i ∈ u, w i := by
  classical
  refine (sum_le_sum (s:=v) (fun j _ => band_quad d p lo (g j))).trans ?_
  simp only [g.orthonormal.norm_eq_one,one_pow,mul_one,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right (nn i) ?_
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun j => ⟪f i,g j⟫^2)
    (subset_univ v) (fun _ _ _ => sq_nonneg _)
  rw [g.sum_sq_inner_left,f.orthonormal.norm_eq_one,one_pow] at h
  exact h

end Front
end BGT.Gap.Power.Rotations
