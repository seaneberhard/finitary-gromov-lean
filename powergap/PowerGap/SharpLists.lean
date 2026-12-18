/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SharpPurity
public import PowerGap.LowOrders

/-! Use separate estimates for the first two orders before paying for the tail of the sampling variance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D U A B C E : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype U] [Fintype A] [Fintype B] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : Finset I} {v : (I → D) → E} {θ δ : ℝ}

theorem sharp_square {j d n c : ℝ} (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 100*j^4 ≤ d*c^2) :
    j^4*(d*n^2) ≤ c^2 := by
  apply le_of_mul_le_mul_left _ q
  calc
    d*(j^4*(d*n^2)) = (d*n)^2*j^4 := by ring
    _ ≤ 10^2*j^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 2) (by positivity)
    _ ≤ _ := by norm_num; exact fit

theorem sharp_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (tp : 0 ≤ θ)
    (fit₁ : 1000*(Fintype.card I:ℝ)^3 ≤ (finrank ℝ E:ℝ)^2*θ^3)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₂ : 100*(Fintype.card I:ℝ)^4 ≤ (finrank ℝ E:ℝ)*c^2)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(7*θ) +
      (2 / (Fintype.card M:ℝ))^2*(1+w*(2*(Fintype.card I:ℝ))+c) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^3) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have s := purity_one_total b norm cap (by positivity) tp
    (cubic_room (by positivity) dp (norm_nonneg _) flat fit₁)
  have t := purity_two_sharp b norm cap (by positivity) wp f₀ cp
    (sharp_square dp (norm_nonneg _) flat fit₂)
  have q := ordered_variance M norm (s.trans_eq (by ring : 3*(2*θ)+θ = 7*θ)) t size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
