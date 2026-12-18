/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SuffixBound

/-! Add a sum of singleton blocks whose positions avoid those already used in the product. -/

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

variable {K L : (I → D) → (I → D) → E →L[ℝ] E}
  {A B A' B' : Rows (I → D) E →L[ℝ] Rows (I → D) E}

def singlePart (v : (I → D) → E) (t : Finset I) := ∑ i ∈ t, block v {i}

def stepSize (v : (I → D) → E) := (Fintype.card I:ℝ)*‖mat (raw v)‖

theorem SuffixBound.add (b : SuffixBound s B δ) (dp : 0 ≤ δ) (v : (I → D) → E)
    (a : Disjoint t s) :
    SuffixBound (t ∪ s) (singlePart v t * B) (stepSize v*δ) := by
  intro r K h
  obtain ⟨u,w⟩ := disjoint_union_right.mp h
  rw [singlePart,sum_mul,mul_sum]
  refine (norm_sum_le t (fun i => onSlots r K * (block v {i} * B))).trans ?_
  refine ((sum_le_sum (fun i hi =>
    b.step dp v (disjoint_singleton_left.mpr (disjoint_left.mp a hi)) w
      (disjoint_singleton_right.mpr (disjoint_right.mp u hi)) K)).trans ?_)
  rw [sum_const,nsmul_eq_mul,stepSize]
  have c : (t.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ t
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by ring)

theorem SuffixBound.last (b : SuffixBound s B δ) (dp : 0 ≤ δ) (v : (I → D) → E)
    (a : Disjoint t s) :
    ‖singlePart v t * B‖ ≤ stepSize v*δ := by
  rw [singlePart,sum_mul]
  refine (norm_sum_le t (fun i => block v {i} * B)).trans ?_
  refine ((sum_le_sum (fun i hi =>
    b {i} (fun x z => rankOne ℝ (v x) (v z))
      (disjoint_singleton_left.mpr (disjoint_left.mp a hi)))).trans ?_)
  simp only [dual_marginal]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (flipped_cap v {i}) dp)).trans ?_
  rw [sum_const,nsmul_eq_mul,stepSize,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_univ t) (norm_nonneg (mat (raw v)))) dp

end Sketch
end BGT.Gap.Power.Rotations
