/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaintPurity
public import PowerGap.FifthVariance
public import PowerGap.QuadruplePurity
public import PowerGap.QuarticLists
public import PowerGap.TripleScale

/-! Use a finer bound on the largest pair eigenvalue than the scale paid for the sum of purities. -/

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

theorem separate_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    {θ₀ : ℝ} (tp : 0 ≤ θ) (raise : θ ≤ θ₀)
    (fit₁ : 100000*(Fintype.card I:ℝ)^5 ≤ (finrank ℝ E:ℝ)^4*θ₀^5)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₂ : 100000*((Fintype.card I:ℝ)^2)^5 ≤ (finrank ℝ E:ℝ)^4*c^5)
    (fit₃ : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E)
    {q : ℝ} (fit₄ : 100*(Fintype.card I:ℝ)^6 ≤ (finrank ℝ E:ℝ)*q^2)
    (lo : (Fintype.card I:ℝ) ≤ q) (mid : w*(Fintype.card I:ℝ)^2 ≤ q)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(10^20*(2*θ₀)+100*θ₀) +
      (2 / (Fintype.card M:ℝ))^2*(10^20*(1+w*(2*(Fintype.card I:ℝ)))+100*c) +
      (2 / (Fintype.card M:ℝ))^3*(7*q) +
      (2 / (Fintype.card M:ℝ))^4*(5*(Fintype.card I:ℝ)^3) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^5) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have hi := tp.trans raise
  have s := purity_one_fifth b norm
    (fun i => (cap i).trans (mul_le_mul_of_nonneg_left raise (by norm_num))) (by positivity) hi
    (fifth_room (by positivity) dp (norm_nonneg _) flat fit₁)
  have t := purity_two_fifth b norm cap (by positivity) wp f₀ cp
    (fifth_room (sq_nonneg _) dp (norm_nonneg _) flat fit₂)
  have g := triple_adjusted b norm cap dp flat (by positivity) wp f₀
    (le_trans (by positivity) lo) fit₄ lo mid
  have r := purity_four_estimate b norm dp flat fit₃
  have q := fifth_variance M norm s t g r size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
