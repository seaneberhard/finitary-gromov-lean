/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairMass

/-! A spectral cut bounds the quadratic form in terms of the leakage into its high space. -/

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


omit [FiniteDimensional ℝ E] in
theorem diag_entry (diag : Diagonal f W w₀) (i : ι) :
    ⟪W (f i),f i⟫ = w₀ i := by
  rw [diag.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,f.orthonormal.norm_eq_one,
    one_pow,mul_one]

omit [FiniteDimensional ℝ E] in
theorem diag_data {f₀ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E}
    {a : Fin (finrank ℝ E) → ℝ} (c : Covariance W) (diag : Diagonal f₀ W a) :
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i ≤ 1) ∧ ∀ i, a i ≤ 1 := by
  have nn (i) := (c.positive _).trans_eq (diag_entry diag i)
  have tr := c.trace f₀
  simp only [diag_entry diag] at tr
  exact ⟨nn,tr,fun i => (single_le_sum (f:=a) (fun j _ => nn j) (mem_univ i)).trans tr⟩

theorem cut_bound (diag : Diagonal f W w₀) (lo : ∀ i ∉ u, w₀ i ≤ θ)
    (tp : 0 ≤ θ) (bound : ∀ i, w₀ i ≤ 1) (x : E) :
    ⟪W x,x⟫ ≤ θ*‖x‖^2 + ‖(axis f u).starProjection x‖^2 := by
  classical
  rw [eval_quad diag,norm_quad f,← one_mul (‖(axis f u).starProjection x‖^2),
    norm_quad f,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ u
  · have e := inner_starProjection_left_eq_right (axis f u) (f i) x
    rw [axis_proj,ite_eq_left hi,one_smul] at e
    rw [← e,one_mul]
    linarith only [mul_le_mul_of_nonneg_right (bound i) (sq_nonneg ⟪f i,x⟫),
      mul_nonneg tp (sq_nonneg ⟪f i,x⟫)]
  exact (mul_le_mul_of_nonneg_right (lo i hi) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))


end Front
end BGT.Gap.Power.Rotations
