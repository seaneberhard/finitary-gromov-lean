/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SparsePurity

/-! Simultaneous bounds for triples and quadruples with one change of scale. -/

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

theorem scale_tail {j d n c : ℝ} (m : ℕ) (jp : 0 ≤ j)
    (fit : (j^2)^5*(d*n^5) ≤ c^5) :
    (j^(m+2))^5*(d*n^5) ≤ (c*j^m)^5 := by
  rw [pow_add,mul_pow,mul_assoc,mul_comm ((j^m)^5),mul_pow c]
  exact mul_le_mul_of_nonneg_right fit (by positivity)

set_option maxHeartbeats 1300000 in
theorem sparse_estimates (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (cap : ∀ i, ‖mat (raw (reframe (splitAt i D) b v))‖ ≤ θ)
    {w c q : ℝ} (tp : 0 ≤ θ) (p : 0 ≤ w) (u : θ ≤ w^2)
    (fit : ((Fintype.card I:ℝ)^2)^5*((finrank ℝ E:ℝ)*‖mat (raw v)‖^5) ≤ c^5)
    (lo : c*(Fintype.card I:ℝ) ≤ q) (mid : w*(Fintype.card I:ℝ)^2 ≤ q) (cl : 1 ≤ c) :
    (∑ s ∈ (univ : Finset I).powersetCard 3, purity (splitSet s D) v ≤ 10^36*q) ∧
    (∑ s ∈ (univ : Finset I).powersetCard 4, purity (splitSet s D) v ≤
      10^36*q*(Fintype.card I:ℝ)) := by
  have j := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
  have r := (le_mul_of_one_le_left j cl).trans lo
  have qp : 0 ≤ q := j.trans r
  constructor
  · have z := sparse_purity 1 (by decide) b norm cap tp p u
      (by positivity : 0 ≤ c*(Fintype.card I:ℝ)^1) (scale_tail _ j fit)
    norm_num [Nat.choose] at z
    linarith only [z,lo,mid,r,qp]
  have z := sparse_purity 2 (by decide) b norm cap tp p u
    (by positivity : 0 ≤ c*(Fintype.card I:ℝ)^2) (scale_tail _ j fit)
  norm_num [Nat.choose] at z
  linarith only [z,mul_le_mul_of_nonneg_right lo j,mul_le_mul_of_nonneg_right r j,
    mul_le_mul_of_nonneg_right mid j, mul_nonneg qp j]

end Sketch
end BGT.Gap.Power.Rotations
