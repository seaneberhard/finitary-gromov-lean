/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Selection

/-! The covering invariant gives a price proportional to the actual block dimension. Such a price also starts a second selection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module
variable {n h d s j t i : ℕ}

theorem Dense.per_rank (a : Dense n h d s) (p : 0 < n) (cost : 2*n*j ≤ h) :
    2^(d*j) ≤ s := by
  apply (Nat.pow_le_pow_iff_left (by positivity : 2*n^2 ≠ 0)).mp
  rw [← pow_mul]
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) a
  calc
    d*j*(2*n^2) = (n*d)*(2*n*j) := by ring
    _ ≤ allowance n h d := Nat.mul_le_mul (Nat.le_add_right _ _) cost

theorem Dense.from_rank (dim : d ≤ n) (cost : h ≤ n*j) (a : 2^(d*j) ≤ s) :
    Dense n h d s := by
  unfold Dense
  refine le_trans ?_ (Nat.pow_le_pow_left a _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    allowance n h d ≤ (n*d+n*d)*(n*j) :=
      Nat.mul_le_mul (Nat.add_le_add_left (by rw [sq]; exact Nat.mul_le_mul_right _ dim) _) cost
    _ = _ := by ring

theorem Dense.linear_bits (big : 600001 ≤ t) (a : Dense (t^n) (t^h) d s)
    (le : n+i < h) :
    2^(2*(d*t^i)) ≤ s := by
  rw [mul_left_comm]
  refine a.per_rank (pow_pos (by omega) _) ?_
  calc
    _ = 4*t^(n+i) := by rw [pow_add]; ring
    _ ≤ t*t^(n+i) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ t^h := (pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) le)

open scoped Classical
variable {I F : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {W : I → (F ≃ₗᵢ[ℝ] F)} {s₀ : Finset I} {r w : ℕ}

theorem selection_from_rank (a : Schedule n h r w)
    (dim : finrank ℝ F ≤ n) (pos : 0 < finrank ℝ F)
    (high : Dense n h (finrank ℝ F) (price s₀ W (a.ρ 0))) : Selected a W s₀ := by
  have rp := a.rp
  have np := a.np
  have start : Reached a W s₀ 0 := by
    refine ⟨F,inferInstance,inferInstance,inferInstance,s₀,W,LinearIsometry.id,
      LinearIsometry.id,Subset.rfl,pos,by simpa using dim,?_,high⟩
    intro x _ v
    change ‖W x v - W x v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg a.initial (norm_nonneg v)
  let good := (range (n+1)).filter (Reached a W s₀)
  have seed : good.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),start⟩⟩
  obtain ⟨i,hi,last⟩ := exists_max_image _ id seed
  obtain ⟨E,e₁,e₂,e₃,v,U,L,R,sub,ep,space,tracks,b⟩ := (mem_filter.mp hi).2
  have dim' := b.dimension np ep (price_upper v U (a.large i (by omega)))
  refine ⟨i,E,e₁,e₂,e₃,v,U,L,R,sub,ep,space,tracks,b,dim',b.mass dim',?_⟩
  intro cut
  have next := next_depth a sub space tracks b dim' cut
  have bound : i ≤ i*r := Nat.le_mul_of_pos_right _ rp
  have fail := last (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),next⟩)
  exact Nat.not_succ_le_self i fail

end BGT.Gap.Power.Rotations
