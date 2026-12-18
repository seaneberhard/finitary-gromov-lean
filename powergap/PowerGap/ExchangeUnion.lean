/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TransposeBlocks

/-! Regroup two independent strings of indices by exchanging the entries in one of two disjoint sets. -/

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

omit [Fintype I] [Fintype D] in
theorem exchange_twice (s : Finset I) (x y : I → D) :
    exchange s (exchange s x y) (exchange s y x) = x := by
  funext i
  by_cases h : i ∈ s <;> simp [exchange,h]

def exchangePair (s : Finset I) (D : Type) : (I → D) × (I → D) ≃ (I → D) × (I → D) where
  toFun p := (exchange s p.1 p.2,exchange s p.2 p.1)
  invFun p := (exchange s p.1 p.2,exchange s p.2 p.1)
  left_inv p := by simp only [exchange_twice]
  right_inv p := by simp only [exchange_twice]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem exchange_sum (t : Finset I) (f : (I → D) → (I → D) → E) :
    (∑ z, ∑ w, f z w) =
      ∑ a, ∑ b, f (exchange t a b) (exchange t b a) := by
  have h := (exchangePair t D).sum_comp (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h.symm

omit [Fintype I] [Fintype D] in
theorem exchange_combined (h : Disjoint s t) (x a b : I → D) :
    exchange s (exchange t a b) x = exchange t (exchange (s ∪ t) a x) b ∧
    exchange t (exchange t b a) x = exchange t b (exchange (s ∪ t) a x) ∧
    exchange t (exchange s x (exchange t a b)) (exchange t b a) = exchange (s ∪ t) x a := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> by_cases u : i ∈ t
  all_goals simp [exchange,u]
  exact fun v => False.elim (disjoint_right.mp h u v)

end Sketch
end BGT.Gap.Power.Rotations
