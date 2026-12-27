/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandLoss

/-! Use positivity outside a single band to estimate the weighted sum of squares. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}


theorem band_square_cost (π₀ : ι → κ) (w : ∀ i, 0 ≤ wt i)
    (K : ι → ι → ℝ) (p : ∀ i j, 0 ≤ K i j)
    (h : ∀ i j, π₀ i = π₀ j → a ≤ K i j) :
    a*(∑ b ∈ bandIds π₀, bandMass π₀ wt b ^ 2) ≤
      ∑ i, ∑ j, wt i * wt j * K i j := by
  rw [mul_sum,← band_mass_sum π₀ (fun i => ∑ j, wt i * wt j * K i j)]
  apply sum_le_sum
  intro b _
  unfold bandMass
  rw [sq,sum_mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (bandSet π₀ b)) (fun j _ _ => mul_nonneg (mul_nonneg (w i) (w j)) (p i j)))
  apply sum_le_sum
  intro j hj
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left
    (h i j (((band_point _ _ _).mp hi).trans ((band_point _ _ _).mp hj).symm))
    (mul_nonneg (w i) (w j))

end Front
end BGT.Gap.Power.Rotations
