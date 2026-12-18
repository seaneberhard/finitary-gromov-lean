/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuarticPurity
public import PowerGap.QuarticVariance
public import PowerGap.TriplePurity
public import PowerGap.SharpLists

/-! Estimate the signed sampling error through order three and the fourth-order tail. -/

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

theorem quartic_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (tp : 0 ≤ θ)
    (fit₁ : 10000*(Fintype.card I:ℝ)^4 ≤ (finrank ℝ E:ℝ)^3*θ^4)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₂ : 100*(Fintype.card I:ℝ)^4 ≤ (finrank ℝ E:ℝ)*c^2)
    (fit₃ : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(200000010*θ) +
      (2 / (Fintype.card M:ℝ))^2*(1+w*(2*(Fintype.card I:ℝ))+c) +
      (2 / (Fintype.card M:ℝ))^3*(4*(Fintype.card I:ℝ)^2) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^4) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have s := purity_one_quartic b norm cap (by positivity) tp
    (quartic_room dp (norm_nonneg _) flat fit₁)
  have t := purity_two_sharp b norm cap (by positivity) wp f₀ cp
    (sharp_square dp (norm_nonneg _) flat fit₂)
  have g := purity_three_estimate b norm dp flat fit₃
  have q := quartic_variance M norm (s.trans_eq (by ring : 10^8*(2*θ)+10*θ = 200000010*θ)) t g size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
