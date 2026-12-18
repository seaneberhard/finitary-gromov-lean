/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommonAction
public import PowerGap.PositiveEnergy

/-! Bound the sum of all the pair marginals involving one fixed position. -/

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

set_option maxHeartbeats 1200000 in
theorem common_bound (i : I) (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    (cp : 0 ≤ δ) (fit : (Fintype.card I:ℝ)^5*θ^4 ≤ δ^5)
    (x : Rows (I → D) E) :
    ‖pairList i v x‖^2 ≤ (10^20*1+100*δ)*⟪pairList i v x,x⟫ := by
  let w := reframe (splitAt i D) b v
  have small : ∑ z, ‖w z‖^2 ≤ 1 := (reframe_total _ _ _).le.trans norm
  have c : (Fintype.card {a // a ≠ i}:ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_subtype_le (fun a : I => a ≠ i))
  have allowance : (Fintype.card {a // a ≠ i}:ℝ)^5*‖mat (raw w)‖^4 ≤ δ^5 :=
    le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) c 5)
      (pow_le_pow_left₀ (norm_nonneg (mat (raw w))) cap 4) (by positivity) (by positivity)) fit
  have high := five_single small cp allowance
  rw [← real_inner_self_eq_norm_sq,pairRows_inner i b,pairRows_inner i b (pairList i v x) x,
    pairRows_action,real_inner_self_eq_norm_sq]
  have p := block_family (fun j : {a // a ≠ i} => {j}) small
  exact p.sum_energy (by positivity) high _

end Sketch
end BGT.Gap.Power.Rotations
