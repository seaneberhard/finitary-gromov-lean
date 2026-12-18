/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LimitedExpansion

/-! Begin selection after the unused part of the dimension bound. The remaining depth is controlled by the true dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule

variable {n h r w i : ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : I → (F ≃ₗᵢ[ℝ] F)} {s₀ s : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}
  (a : Schedule n h r w)

theorem late_selection [FiniteDimensional ℝ F] {z : ℕ} (z0 : z*r < n)
    (dim : finrank ℝ F + z*r ≤ n)
    (many : 2^h ≤ price s₀ W (a.ρ z)) :
  ∃ (i : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E))
    (L R : E →ₗᵢ[ℝ] F), z ≤ i ∧ s ⊆ s₀ ∧ 0 < finrank ℝ E ∧ finrank ℝ E + i*r ≤ n ∧
      Tracks s W U L R (a.δ i) ∧ Dense n h r (finrank ℝ E) (price s U (a.ρ i)) ∧
      h ≤ 32*n*finrank ℝ E ∧ 2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) ∧ ¬ Splits a i s U := by
  classical
  have rp := a.rp
  have np := a.np
  have hp := a.hp
  have start : Reached a W s₀ z := by
    have pos : 0 < finrank ℝ F := by
      have bound := many.trans (price_upper s₀ W (a.large z z0))
      have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
      by_contra! d
      rw [show finrank ℝ F = 0 by omega] at le
      simp at le
      omega
    refine ⟨F,inferInstance,inferInstance,inferInstance,s₀,W,LinearIsometry.id,LinearIsometry.id,Subset.rfl,pos,
      dim,?_,dense_start (by omega) many⟩
    intro x _ v
    change ‖W x v - W x v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (a.nonneg z z0) (norm_nonneg v)
  let good := (range (n+1)).filter (Reached a W s₀)
  have zv : z ≤ z*r := Nat.le_mul_of_pos_right _ rp
  have zin : z ∈ good := mem_filter.mpr ⟨mem_range.mpr (by omega),start⟩
  have seed : good.Nonempty := ⟨z,zin⟩
  obtain ⟨i,hi,last⟩ := exists_max_image _ id seed
  obtain ⟨E,e₁,e₂,e₃,s,U,L,R,sub,pos,space,tracks,high⟩ := (mem_filter.mp hi).2
  have dim' := high.dimension np pos (price_upper s U (a.large i (by omega)))
  refine ⟨i,E,e₁,e₂,e₃,s,U,L,R,last z zin,sub,pos,space,tracks,high,dim',high.mass dim',?_⟩
  intro cut
  have next := next_depth a sub space tracks high cut
  have bound : i ≤ i*r := Nat.le_mul_of_pos_right _ rp
  have fail := last (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),next⟩)
  exact Nat.not_succ_le_self i fail

end Sketch
end BGT.Gap.Power.Rotations
