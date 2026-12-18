/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuarticSum
public import PowerGap.FourCap
public import PowerGap.TotalPurity

/-! Pay one output dimension on four distinct input slots in the total purity bound. -/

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

theorem quartic_room {j d n c : ℝ} (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 10000*j^4 ≤ d^3*c^4) :
    j^4*(d*n^4) ≤ c^4 := by
  apply le_of_mul_le_mul_left _ (pow_pos q 3)
  calc
    d^3*(j^4*(d*n^4)) = (d*n)^4*j^4 := by ring
    _ ≤ 10^4*j^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 4) (by positivity)
    _ ≤ _ := by norm_num; exact fit

theorem purity_one_quartic (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (tt : 0 ≤ θ) (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^4*((finrank ℝ E:ℝ)*‖mat (raw v)‖^4) ≤ δ^4) :
    ∑ i, purity (splitAt i D) v ≤ 10^8*θ+10*δ := by
  simp_rw [block_purity (single_cooperates _)]
  refine (tested_sum (fun i => block v {i}) _ (rows_small norm)).trans
    (quartic_sum_bound (one_family b cap) tt (by positivity) extra fit ?_)
  exact fun _ _ _ _ a d c h y z => four_cap b v (disjoint_singleton.mpr a)
    (disjoint_singleton.mpr d) (disjoint_singleton.mpr c)
    (disjoint_singleton.mpr h) (disjoint_singleton.mpr y) (disjoint_singleton.mpr z)

end Sketch
end BGT.Gap.Power.Rotations
