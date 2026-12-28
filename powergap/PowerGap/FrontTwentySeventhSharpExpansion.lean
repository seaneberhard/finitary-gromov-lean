/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSharpMatrix

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Resolving the Gram matrix into orthogonal slices. -/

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

theorem projected_pair (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (v w : E) :
    ⟪(axis f s).starProjection v,(axis f s).starProjection w⟫ =
    ∑ i ∈ s, ⟪v,f i⟫ * ⟪w,f i⟫ := by
  have p := axis_energy f s (v+w)
  rw [map_add,norm_add_sq_real,axis_energy,axis_energy] at p
  have h : ∑ i ∈ s, ⟪v+w,f i⟫^2 =
      (∑ i ∈ s, ⟪v,f i⟫^2) + (∑ i ∈ s, ⟪w,f i⟫^2) + 2*∑ i ∈ s, ⟪v,f i⟫ * ⟪w,f i⟫ := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_add_left]
    ring
  linarith only [p,h]

omit [Fintype A₀] in
theorem projected_gram (f : OrthonormalBasis ι ℝ E) (s : Finset ι) (x : A₀ × C₀ → E) (r q : A₀) :
    ⟪groupedRows ((axis f s).starProjection ∘ x) q, groupedRows ((axis f s).starProjection ∘ x) r⟫ =
    ∑ i ∈ s, sliceGram (sliceCoords x (f i)) r q := by
  rw [real_inner_comm]
  simp only [groupedRows,PiLp.inner_apply,Function.comp_apply,projected_pair]
  rw [sum_comm]
  rfl

variable {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}

theorem Across.trimmed_sum (h : Across x a) (ap : 0 ≤ a)
    (diag : Diagonal f (mat (raw x)) l) (s : Finset ι) :
    ‖raw (groupedRows ((axis f s).starProjection ∘ x))‖^2 ≤
      (∑ i ∈ s, ∑ j ∈ s, min (l i) (l j))*a := by
  rw [raw_gram]
  simp_rw [projected_gram]
  rw [square_exchange s (fun i => sliceGram (sliceCoords x (f i))),sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun j _ => h.both_products ap diag i j

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
