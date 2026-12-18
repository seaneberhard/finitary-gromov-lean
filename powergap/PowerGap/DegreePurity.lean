/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CutSets
public import PowerGap.QuadruplePurity

/-! A uniform bound on the sum of the purities at any positive order. -/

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

theorem degree_purity (m : ℕ) (b : OrthonormalBasis D ℝ E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) (dp : 0 < (finrank ℝ E:ℝ))
    (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10)
    (fit : 100*(Fintype.card I:ℝ)^2 ≤ finrank ℝ E) :
    ∑ s ∈ (univ : Finset I).powersetCard (m+1), purity (splitSet s D) v ≤
      ((m:ℝ)+2)*(Fintype.card I:ℝ)^m := by
  let S := (univ : Finset I).powersetCard (m+1)
  rw [sum_subtype S (p := fun s => s ∈ S) (fun _ => Iff.rfl)]
  simp_rw [block_purity (split_cooperates _)]
  have c : (Fintype.card (CutSet I m):ℝ) ≤ (Fintype.card I:ℝ)^(m+1) := by
    exact_mod_cast (slot_degree_count (I := I) (m := m))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2)
    (show 0 ≤ (finrank ℝ E:ℝ)*‖mat (raw v)‖^2 by positivity)
  have step {j d n : ℝ} (p : 0 < d) (r : 0 ≤ n)
      (u : d*n ≤ 10) (v : 100*j^2 ≤ d) : j^2*(d*n^2) ≤ 1 := by
    apply le_of_mul_le_mul_left _ p
    calc
      d*(j^2*(d*n^2)) = (d*n)^2*j^2 := by ring
      _ ≤ 10^2*j^2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) u 2) (sq_nonneg _)
      _ ≤ _ := by linarith only [v]
  have l : ((Fintype.card I:ℝ)^(m+1))^2*((finrank ℝ E:ℝ)*‖mat (raw v)‖^2) ≤
      ((Fintype.card I:ℝ)^m)^2 := by
    rw [pow_succ _ m,mul_pow,mul_assoc]
    exact mul_le_of_le_one_right (sq_nonneg _) (step dp (norm_nonneg _) flat fit)
  have q := overlap_sum_bound (block_family (fun s : CutSet I m => s.val) norm)
    degree_meets degree_meets_count degree_meets_sym (by positivity)
      (show 0 ≤ (Fintype.card I:ℝ)^m by positivity) (h.trans l) (fun _ _ a => pair_cap b v (degree_far_disjoint a))
  push_cast at q
  refine (tested_sum (fun s : CutSet I m => block v s.val) _ (rows_small norm)).trans (q.trans ?_)
  exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
