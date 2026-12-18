/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairIncidence

/-! The sum of the squares of the incident sums counts ordered pairs with their intersection multiplicities. -/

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

omit [FiniteDimensional ℝ E] in
theorem incident_square (v : SlotPair I → E) :
    (∑ p, ∑ q, ((p.val ∩ q.val).card:ℝ)*⟪v p,v q⟫) =
      ∑ i, ‖∑ p ∈ incident i, v p‖^2 := by
  have each (p q : SlotPair I) :
      ((p.val ∩ q.val).card:ℝ)*⟪v p,v q⟫ =
      ∑ i, if i ∈ p.val then if i ∈ q.val then ⟪v p,v q⟫ else 0 else 0 := by
    rw [sum_ite_mem,univ_inter,sum_ite_mem,sum_const,nsmul_eq_mul]
  simp only [each,← real_inner_self_eq_norm_sq]
  simp only [sum_inner]
  simp only [inner_sum]
  simp only [incident,sum_filter]
  conv_lhs =>
    arg 2
    ext p
    rw [sum_comm]
  rw [sum_comm]
  simp only [sum_ite_irrel,sum_const_zero]

theorem incident_cov (p q : SlotPair I) : 625*paintCov p.val q.val =
    4*((p.val ∩ q.val).card:ℝ) + if p = q then 16 else 0 := by
  have a := (mem_powersetCard.mp p.property).2
  have b := (mem_powersetCard.mp q.property).2
  by_cases e : p = q
  · subst q
    simp only [paintCov,paintMean,union_idempotent,inter_self,a,ite_true]
    norm_num
  rw [ite_eq_right e]
  by_cases h : Disjoint p.val q.val
  · rw [paint_zero h,disjoint_iff_inter_eq_empty.mp h]
    simp
  obtain ⟨i,m⟩ := meet_eq_one (a := p) (b := q) (mem_filter.mpr ⟨mem_univ _,h⟩) e
  have c := card_union_add_card_inter p.val q.val
  rw [m,card_singleton,a,b] at c
  rw [paintCov,paintMean,paintMean,paintMean,m,card_singleton,a,b,
    show (p.val ∪ q.val).card = 3 by omega]
  norm_num

end Sketch
end BGT.Gap.Power.Rotations
