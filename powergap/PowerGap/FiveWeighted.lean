/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeightedReverse
public import PowerGap.PaintSum

/-! A dimension-free estimate for a product of five disjoint marginals and the sum over singleton marginals. -/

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

set_option maxHeartbeats 800000 in
theorem five_weighted {p q : Finset I} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (a : Disjoint s t) (d : Disjoint s r) (c : Disjoint t r)
    (h : Disjoint s p) (y : Disjoint t p) (z : Disjoint r p)
    (i : Disjoint s q) (j : Disjoint t q) (k : Disjoint r q) (l : Disjoint p q) :
    ‖block v s * (block v t * (block v r * (block v p * block v q)))‖ ≤
      ‖mat (raw v)‖^4 := by
  have rev := reverse_five v a d c h y z i j k l
  rw [← mul_assoc (flippedBlock v r) (flippedBlock v t),
    ← mul_assoc (flippedBlock v p) (flippedBlock v r * flippedBlock v t)] at rev
  refine (rev.weighted norm).trans ?_
  rw [pow_succ,pow_succ',sq]
  refine mul_le_mul_of_nonneg_right ((norm_mul_le (flippedBlock v p) (flippedBlock v r * flippedBlock v t)).trans (mul_le_mul
    (flipped_cap v p) ?_ (norm_nonneg (flippedBlock v r * flippedBlock v t))
      (norm_nonneg (mat (raw v))))) (norm_nonneg (mat (raw v)))
  exact (norm_mul_le (flippedBlock v r) (flippedBlock v t)).trans (mul_le_mul
    (flipped_cap v r) (flipped_cap v t) (norm_nonneg (flippedBlock v t)) (norm_nonneg (mat (raw v))))

theorem five_single (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (extra : 0 ≤ δ)
    (fit : (Fintype.card I:ℝ)^5*‖mat (raw v)‖^4 ≤ δ^5) :
    ‖∑ i, block v {i}‖ ≤ 10^20*1+100*δ := by
  have p := block_family (fun i : I => {i}) norm
  refine paint_sum (A := fun i => block v {i}) (S := fun i => {i}) p
    zero_le_one (by positivity) extra fit (fun i => card_singleton i) (by decide)
    (fun _ a e => paint_single p a e) ?_
  exact fun _ _ _ _ _ => five_weighted norm

end Sketch
end BGT.Gap.Power.Rotations
