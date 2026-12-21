/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ConvexDescent
public import PowerGap.LateSelection

/-! Selecting a strong block using a threshold that varies with dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

open Submodule

variable {n h r w l i u j : ℕ} {g : ℕ → ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : I → (F ≃ₗᵢ[ℝ] F)} {s₀ s : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}
  (a : Schedule n h r w)

theorem convex_selection [FiniteDimensional ℝ F] {z : ℕ}
    (base : 1 < u) (slope : RankSteps g) (minimum : ∀ e, l ≤ u^(g e))
    (weight : 4*n*w ≤ l*h)
    (slots : j*r ≤ n) (dim : finrank ℝ F ≤ n)
    (first : z + blockDepth u g (finrank ℝ F) ≤ j)
    (many : 1 < price s₀ W (a.ρ z))
    (seed : ConvexDense n h l (finrank ℝ F) (price s₀ W (a.ρ z))) :
  ∃ (i : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E))
    (L R : E →ₗᵢ[ℝ] F), z ≤ i ∧ s ⊆ s₀ ∧ 0 < finrank ℝ E ∧ finrank ℝ E ≤ n ∧ i < j ∧
      Tracks s W U L R (a.δ i) ∧ Dense n h (finrank ℝ E) (finrank ℝ E) (price s U (a.ρ i)) ∧
      h ≤ 32*n*finrank ℝ E ∧ 2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) ∧ ¬ ConvexSplit a l u g i s U := by
  classical
  have rp := a.rp
  have np := a.np
  have z0 : z*r < n := (Nat.mul_lt_mul_of_pos_right
    (by have := depth_positive base g (finrank ℝ F); omega : z < j) rp).trans_le slots
  have start : ConvexReached a l u j g W s₀ z := by
    have pos : 0 < finrank ℝ F := by
      have bound := many.trans_le (price_upper s₀ W (a.large z z0))
      by_contra! d
      rw [show finrank ℝ F = 0 by omega] at bound
      simp at bound
    refine ⟨F,inferInstance,inferInstance,inferInstance,s₀,W,LinearIsometry.id,LinearIsometry.id,Subset.rfl,pos,
      dim,first,?_,seed⟩
    intro x _ v
    change ‖W x v - W x v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (a.nonneg z z0) (norm_nonneg v)
  let good := (range j).filter (ConvexReached a l u j g W s₀)
  have zp := depth_positive base g (finrank ℝ F)
  have zin : z ∈ good := mem_filter.mpr ⟨mem_range.mpr (by omega),start⟩
  have seed : good.Nonempty := ⟨z,zin⟩
  obtain ⟨i,hi,last⟩ := exists_max_image _ id seed
  obtain ⟨E,e₁,e₂,e₃,s,U,L,R,sub,pos,sz,space,tracks,high⟩ := (mem_filter.mp hi).2
  have ix : i < j := mem_range.mp (mem_filter.mp hi).1
  have dim' := high.dense.dimension np pos (price_upper s U (a.large i ((Nat.mul_lt_mul_of_pos_right ix rp).trans_le slots)))
  refine ⟨i,E,e₁,e₂,e₃,s,U,L,R,last z zin,sub,pos,sz,ix,tracks,high.dense,dim',high.dense.mass dim',?_⟩
  intro cut
  have next := convex_next a base slope minimum weight slots sub sz space tracks high cut
  have bound : i+1 < j := by
    obtain ⟨E',f₁,f₂,f₃,_,_,_,_,_,_,_,v,_⟩ := next
    have := depth_positive base g (finrank ℝ E')
    omega
  exact Nat.not_succ_le_self i (last (i+1) (mem_filter.mpr ⟨mem_range.mpr bound,next⟩))

end BGT.Gap.Power.Rotations
