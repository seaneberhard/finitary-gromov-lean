/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhSharpExpansion
public import PowerGap.FrontTwentySeventhSharpMass

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The weighted estimate for the discarded directions avoids logarithmic loss. -/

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

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E} {l : ι → ℝ}
    {y : B₀ × C₀ → E} {d ρ γ : ℝ}

theorem low_squares (diag : Diagonal f (mat (raw y)) l)
    {r s : Finset ι} (hp : ∀ i ∈ r, 0 < l i) (low : ∀ i ∈ r, i ∉ s) :
    ∑ i ∈ r, l i ^2 ≤ ‖raw ((axis f s)ᗮ.starProjection ∘ y)‖^2 := by
  rw [pair_norm f]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ r) (fun _ _ _ => sq_nonneg _))
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (hp i hi).le (low_diagonal diag (low i hi)) 2

theorem weighted_small (diag : Diagonal f (mat (raw y)) l)
    (dp : 0 < d) {s : Finset ι} (hi : ∀ i ∈ s, 2/d < l i)
    (bad : ∀ w : ℝ, 1 ≤ w → ∃ r : Finset ι,
      (∀ i ∈ r, 2*w/d < l i) ∧ 16*d*‖raw ((axis f r)ᗮ.starProjection ∘ y)‖^2 < ρ*w^2)
    {u : Finset ι} (us : u ⊆ s) {b : ℝ} (bp : 0 < b) (cap : ∀ i ∈ u, l i ≤ b)
    (rp : 0 ≤ ρ) :
    ∑ i ∈ u, l i^2 ≤ (ρ*d/64)*b^2 := by
  rcases u.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]; positivity
  obtain ⟨j,hj⟩ := ne
  have q := ((div_lt_iff₀ dp).mp (hi j (us hj))).trans_le (mul_le_mul_of_nonneg_right (cap j hj) dp.le)
  obtain ⟨r,hr,m⟩ := bad (b*d/2) (by linarith)
  have v := low_squares (r:=u) (s:=r) diag
    (fun i h => lt_trans (by positivity) (hi i (us h))) (fun i h h' => by
      have e := (div_lt_iff₀ dp).mp (hr i h')
      linarith only [e, mul_le_mul_of_nonneg_right (cap i h) dp.le])
  refine v.trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*d)
  linarith only [m]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
