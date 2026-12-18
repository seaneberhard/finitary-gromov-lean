/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderVariance

/-! Apply the two total-purity estimates when the distinguished marginal is nearly flat. -/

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

theorem cubic_room {j d n δ : ℝ} (p : 0 ≤ j) (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 1000*j^3 ≤ d^2*δ^3) :
    j^3*(d*n^3) ≤ δ^3 := by
  apply le_of_mul_le_mul_left _ (pow_pos q 2)
  calc
    d^2*(j^3*(d*n^3)) = (d*n)^3*j^3 := by ring
    _ ≤ 10^3*j^3 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 3) (by positivity)
    _ ≤ _ := by norm_num; exact fit

theorem square_room {j d n : ℝ} (q : 0 < d) (r : 0 ≤ n)
    (flat : d*n ≤ 10) (fit : 100*j^2 ≤ d) :
    j^4*(d*n^2) ≤ j^2 := by
  apply le_of_mul_le_mul_left _ q
  calc
    d*(j^4*(d*n^2)) = (d*n)^2*j^4 := by ring
    _ ≤ 10^2*j^4 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) flat 2) (by positivity)
    _ ≤ _ := by
      have a := mul_le_mul_of_nonneg_right fit (sq_nonneg j)
      linarith only [a]

theorem tight_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (tp : 0 ≤ θ)
    (fit₁ : 1000*(Fintype.card I:ℝ)^3 ≤ (finrank ℝ E:ℝ)^2*θ^3)
    (fit₂ : 100*(Fintype.card I:ℝ)^2 ≤ (finrank ℝ E:ℝ))
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(7*θ) +
      (2 / (Fintype.card M:ℝ))^2*(2*(Fintype.card I:ℝ)+(Fintype.card I:ℝ)) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^3) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have s := purity_one_total b norm cap (by positivity) tp
    (cubic_room (by positivity) dp (norm_nonneg _) flat fit₁)
  have t := purity_two_total b norm (Nat.cast_nonneg (Fintype.card I)) (square_room dp (norm_nonneg _) flat fit₂)
  have q := ordered_variance M norm (s.trans_eq (by ring : 3*(2*θ)+θ = 7*θ)) t size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
