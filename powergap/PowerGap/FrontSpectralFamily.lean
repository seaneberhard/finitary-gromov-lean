/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairSlots

/-! Weighted spectral vectors give the covariance and every partial sum exactly. -/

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


def weighted (f : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (i : ι) := √(w i) • f i

def packet (u : Finset ι) (y : ι → E) : E →L[ℝ] E :=
  ∑ i ∈ u, rankOne ℝ (y i) (y i)

omit [FiniteDimensional ℝ E] in
theorem weighted_norm (f : OrthonormalBasis ι ℝ E) (nn : ∀ i, 0 ≤ w₀ i) (i : ι) :
    ‖weighted f w₀ i‖^2 = w₀ i := by
  rw [weighted,norm_smul,f.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (nn i)]

omit [FiniteDimensional ℝ E] in
theorem weighted_at [DecidableEq ι] (f : OrthonormalBasis ι ℝ E)
    (nn : ∀ i, 0 ≤ w₀ i) (u : Finset ι) (i : ι) :
    packet u (weighted f w₀) (f i) = if i ∈ u then w₀ i • f i else 0 := by
  rw [packet,_root_.sum_apply]
  have off (j : ι) (_ : j ∈ u) (ne : j ≠ i) :
      rankOne ℝ (weighted f w₀ j) (weighted f w₀ j) (f i) = 0 := by
    rw [weighted,rankOne_apply,real_inner_smul_left,f.orthonormal.inner_eq_zero ne,
      mul_zero,zero_smul]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,sum_eq_single_of_mem i h off,weighted,rankOne_apply,
      real_inner_smul_left,real_inner_self_eq_norm_sq,f.orthonormal.norm_eq_one,
      one_pow,mul_one,smul_smul,← sq,Real.sq_sqrt (nn i)]
  rw [ite_eq_right h]
  exact sum_eq_zero fun j hj => off j hj (by rintro rfl; contradiction)


end Front
end BGT.Gap.Power.Rotations
