/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SixthLists
public import PowerGap.SparseEstimates
public import PowerGap.SeventhVariance

/-! Control the first six orders and the geometric tail with a common set of lists. -/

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

theorem seventh_lists [DecidableEq D] (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (b : OrthonormalBasis D ℝ E) (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ 2*θ)
    (dp : 0 < (finrank ℝ E:ℝ)) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    {θ₀ : ℝ} (tp : 0 ≤ θ) (raise : θ ≤ θ₀)
    (fit₁ : 10^7*(Fintype.card I:ℝ)^7 ≤ (finrank ℝ E:ℝ)^6*θ₀^7)
    {w c : ℝ} (wp : 0 ≤ w) (cp : 0 ≤ c) (f₀ : 2*θ ≤ w^2)
    (fit₀ : (Fintype.card I:ℝ)^5*(2*θ)^4 ≤ c^5)
    (fit₂ : 100000*((Fintype.card I:ℝ)^2)^5 ≤ (finrank ℝ E:ℝ)^4*c^5)
    (fit₃ : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E)
    {q : ℝ} (cl : 1 ≤ c)
    (lo : c*(Fintype.card I:ℝ) ≤ q) (mid : w*(Fintype.card I:ℝ)^2 ≤ q)
    (size : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2)
    {a : ℝ} (ap : 0 < a)
    (cost : 2*((2 / (Fintype.card M:ℝ))*(10^20*(2*θ₀)+100*θ₀) +
      (2 / (Fintype.card M:ℝ))^2*(10^20*(10^20*1+100*c)+100*c) +
      (2 / (Fintype.card M:ℝ))^3*(10^36*q) +
      (2 / (Fintype.card M:ℝ))^4*(10^36*q*(Fintype.card I:ℝ)) +
      (2 / (Fintype.card M:ℝ))^5*(6*(Fintype.card I:ℝ)^4) +
      (2 / (Fintype.card M:ℝ))^6*(7*(Fintype.card I:ℝ)^5) +
      2*((Fintype.card I:ℝ)*(2 / Fintype.card M))^7) ≤ a) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤ a ∧
      padEnergy u v ≤ 4*Fintype.card (I → M) := by
  have hi := tp.trans raise
  have s := purity_seven b norm
    (fun i => (cap i).trans (mul_le_mul_of_nonneg_left raise (by norm_num))) (by positivity) hi
    (seven_room dp (norm_nonneg _) (by positivity) flat fit₁)
  have t := purity_two_incident b norm cap cp fit₀
    (fifth_room (sq_nonneg _) dp (norm_nonneg _) flat fit₂)
  obtain ⟨g,r⟩ := sparse_estimates b norm cap (by positivity) wp f₀
    (fifth_room (sq_nonneg _) dp (norm_nonneg _) flat fit₂) lo mid cl
  have j5 : ∑ s ∈ (univ : Finset I).powersetCard 5, purity (splitSet s D) v ≤
      6*(Fintype.card I:ℝ)^4 := by
    have h := degree_purity 4 b norm dp flat fit₃
    norm_num at h
    exact h
  have j6 : ∑ s ∈ (univ : Finset I).powersetCard 6, purity (splitSet s D) v ≤
      7*(Fintype.card I:ℝ)^5 := by
    have h := degree_purity 5 b norm dp flat fit₃
    norm_num at h
    exact h
  have q := seventh_variance M norm s t g r j5 j6 size
  obtain ⟨u,h,e⟩ := joint_budget _ _ (half_pos ap) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg u v)
    (q.trans (by linarith only [cost])) (pad_bound M norm size)
  exact ⟨u,h.trans_eq (mul_div_cancel₀ _ (by norm_num)), e.trans_eq (by ring)⟩

end Sketch
end BGT.Gap.Power.Rotations
