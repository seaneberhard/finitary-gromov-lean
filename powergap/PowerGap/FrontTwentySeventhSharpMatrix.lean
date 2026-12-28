/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSharpCross

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The third marginal controls the product of two Gram matrices. -/

section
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

variable {x : A₀ × C₀ → E} {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem Across.column_bound (h : Across x a) (ap : 0 ≤ a) (b : A₀ → ℝ) :
    FrameBound (fun k => ∑ i, b i • x (i,k)) ((∑ i, b i ^2)*a) := by
  refine FrameBound.of_sum (by positivity) fun f => ?_
  have u : ∑ k, f k • ∑ i, b i • x (i,k) = ∑ i, b i • ∑ k, f k • x (i,k) := by
    simp only [smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => smul_comm _ _ _
  rw [u,mul_assoc]
  exact (weight_vector b (fun i => ∑ k, f k • x (i,k))).trans
    (mul_le_mul_of_nonneg_left (h f) (by positivity))

def sliceCoords (x : A₀ × C₀ → E) (v : E) (r : A₀) (k : C₀) : ℝ := ⟪x (r,k),v⟫

variable {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}

theorem Across.product_le (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (u v : ι) :
    ∑ r, ∑ s, sliceGram (sliceCoords x (f u)) r s * sliceGram (sliceCoords x (f v)) r s ≤
    l u * a := by
  rw [slice_product,← diag_entry diag,raw_energy,Fintype.sum_prod_type,sum_comm (f:=fun r k => ⟪x (r,k),f u⟫^2),sum_mul]
  refine sum_le_sum fun k _ => ?_
  have b := h.column_bound ap (fun i => ⟪x (i,k), f u⟫) (f v)
  simp only [sum_inner,real_inner_smul_left, f.orthonormal.norm_eq_one, one_pow, mul_one] at b
  exact b

theorem Across.both_products (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (u v : ι) :
    ∑ r, ∑ s, sliceGram (sliceCoords x (f u)) r s * sliceGram (sliceCoords x (f v)) r s ≤
    min (l u) (l v) * a := by
  rcases le_total (l u) (l v) with uv|vu
  · rw [min_eq_left uv]; exact h.product_le ap diag u v
  rw [min_eq_right vu]
  refine le_trans (le_of_eq ?_) (h.product_le ap diag v u)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
