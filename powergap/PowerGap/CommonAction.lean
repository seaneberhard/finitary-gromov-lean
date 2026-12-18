/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairFrame

/-! Transport the sum of the pair operators through the regrouping of a single slot. -/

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

def pairList (i : I) (v : (I → D) → E) :=
  ∑ j : {a // a ≠ i}, block v {i,j.val}

def pairRows (i : I) (b : OrthonormalBasis D ℝ E) (x : Rows (I → D) E) :=
  WithLp.toLp 2 (reframe (splitAt i D) b x.ofLp)

theorem pairRows_inner (i : I) (b : OrthonormalBasis D ℝ E) (x y : Rows (I → D) E) :
    ⟪x,y⟫ = ⟪pairRows i b x,pairRows i b y⟫ := by
  rw [PiLp.inner_apply (pairRows i b x)]
  exact reframe_pair (splitAt i D) b x y

set_option maxHeartbeats 800000 in
theorem pairRows_action (i : I) (b : OrthonormalBasis D ℝ E)
    (v : (I → D) → E) (x : Rows (I → D) E) :
    pairRows i b (pairList i v x) =
      (∑ j, block (reframe (splitAt i D) b v) {j}) (pairRows i b x) := by
  ext y
  simp only [pairRows,pairList,sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  simp_rw [← pair_frame]
  simp only [reframe,pack,Finset.sum_apply,sum_tmul]
  exact sum_comm

end Sketch
end BGT.Gap.Power.Rotations
