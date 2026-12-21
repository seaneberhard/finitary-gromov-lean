/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermRest
public import PowerGap.LocalBlockMotion

/-! Small restrictions on all spectral blocks imply a small transformation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}
variable {c : Finset (Finset (Spectrum.Axis E))}

theorem terminal_columns (Y : Rot E) (p : 0 ≤ ε)
    (c : ∀ i, ‖A (angleBasis Y i)‖ ≤ ε) : ‖A‖ ≤ dR E * ε := by
  let b := angleBasis Y
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (dR_nonneg _) p)
  intro v
  have m (i) : ‖⟪b i,v⟫ • A (b i)‖ ≤ ε*‖v‖ := by
    rw [norm_smul,mul_comm]
    apply mul_le_mul (c i) _ (norm_nonneg _) p
    exact (norm_inner_le_norm (𝕜 := ℝ) (b i) v).trans_eq (by
      rw [b.orthonormal.norm_eq_one,one_mul])
  have e : (∑ i, ⟪b i,v⟫ • A (b i)) = A v := by
    simpa only [map_sum,map_smul] using congrArg A (b.sum_repr' v)
  rw [← e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => m i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]
  rfl

theorem allAxes_close
    (h : U ∈ subspaceGroup (axesIn Y c))
    (k : U ∈ subspaceGroup (tailAxes Y c))
    (a : Motion (fun i => actionAt (axesIn Y c i)) univ U ε)
    (b : Motion (fun i => actionAt (tailAxes Y c i)) univ U ε)
    (p : 0 ≤ ε) : ud U 1 ≤ dR E * ε := by
  refine terminal_columns Y p fun i => ?_
  have t : ‖U (angleBasis Y i)-(1 : Rot E) (angleBasis Y i)‖ ≤ ε*‖angleBasis Y i‖ := by
    by_cases y : i ∈ c.biUnion id
    · obtain ⟨s,z,q⟩ := mem_biUnion.mp y
      have r := a ⟨s,z⟩ (mem_univ _)
      rw [← (actions_inside (axesIn Y c)).unit ⟨s,z⟩] at r
      exact action_column h (Subgroup.one_mem _) r
        (Submodule.subset_span ⟨⟨i,q⟩,rfl⟩)
    have r := b () (mem_univ _)
    rw [← (actions_inside (tailAxes Y c)).unit ()] at r
    exact action_column k (Subgroup.one_mem _) r
      (Submodule.subset_span ⟨⟨i,Finset.mem_sdiff.mpr ⟨mem_univ _,y⟩⟩,rfl⟩)
  rw [(angleBasis Y).orthonormal.norm_eq_one,mul_one] at t
  exact t

end Sketch
end BGT.Gap.Power.Rotations
