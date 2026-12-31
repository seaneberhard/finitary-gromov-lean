/- Growth project. The common exponent and the relative bound for finite simple diameter.
   Apache-2.0. -/
module
public import PowerGap.BeyondBounds
public import PowerGap.UniformAssemble

@[expose] public noncomputable section
namespace Growth.BeyondFour
open BGT.Gap.Power Real
universe w
/-- One pair of constants, chosen before the exponent, group, marking and radii. -/
theorem interval :
    ∃ c d, 0 < c ∧ 0 < d ∧ ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 →
      CommonEstimates.Bounds.{w} α c d :=
  CommonEstimates.interval.{w} Uniform.starting_cover Uniform.cover_step Uniform.known

/-- The absolute and complete relative certificates at the endpoint. -/
theorem endpoint :
    ∃ c d, 0 < c ∧ 0 < d ∧
      Certificate.{w} (40000001/10000000) c ∧
      Ratio.CompleteCertificate.{w} (40000001/10000000) d := by
  obtain ⟨c,d,p,q,h⟩ := interval.{w}
  have s := h (40000001/10000000) (by norm_num) le_rfl
  exact ⟨c,d,p,q,s.absolute,s.relative⟩

/-- The original generating set is allowed in the denominator. -/
theorem relative_diameter :
    ∃ d > (0:ℝ), ∀ {G : Type w} [Group G] [Finite G] [IsSimpleGroup G] (A : Finset G),
      Subgroup.closure (A:Set G) = ⊤ → ¬ IsMulCommutative G →
      2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
        (d⁻¹*log ((Nat.card G:ℝ)/A.card))^(10000000/40000001:ℝ) := by
  obtain ⟨c,d,_,q,h⟩ := interval.{w}
  refine ⟨d,q,?_⟩
  rw [←CommonEstimates.reciprocal.1]
  exact (h (40000001/10000000) (by norm_num) le_rfl).diameter
end Growth.BeyondFour
end
