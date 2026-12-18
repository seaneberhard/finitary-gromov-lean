/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TripleIntersections
public import PowerGap.ScaledOverlap

/-! Apply the triple overlap estimate with one common dimension factor to cover all three contributions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

theorem triple_square {j d n δ : ℝ} (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 100*j^6 ≤ d*δ^2) :
    j^6*(d*n^2) ≤ δ^2 := by
  apply le_of_mul_le_mul_left _ q
  calc
    d*(j^6*(d*n^2)) = (d*n)^2*j^6 := by ring
    _ ≤ 10^2*j^6 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 2) (by positivity)
    _ ≤ d*δ^2 := by norm_num; exact fit

theorem triple_adjusted (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    {w : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2) (extra : 0 ≤ δ)
    (fit : 100*(Fintype.card I:ℝ)^6 ≤ (finrank ℝ E:ℝ)*δ^2)
    (low : (Fintype.card I:ℝ) ≤ δ)
    (mid : w*(Fintype.card I:ℝ)^2 ≤ δ) :
    ∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ 7*δ := by
  have g := purity_three_sharp b norm cap tp p u extra
    (triple_square dp (norm_nonneg _) flat fit)
  linarith only [low,mid,g]

end Sketch
end BGT.Gap.Power.Rotations
