/- The finite group estimates at the common endpoint.
   Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiniteCriteria
public import PowerGap.BeyondFour

@[expose] public noncomputable section
namespace Growth.FiniteGroups
open Growth.SubnormalBound Growth.FiniteCriteria
open BGT.Gap.Power BGT.Gap.Power.Ratio Real
universe u

/-- Input to all the finite group criteria. Both the global parameter
    and its restriction to kernels inside the outer ball are allowed. -/
theorem uniform :
    ∃ d, Growth.FiniteCriteria.Uniform.{u} (40000001/10000000) d := by
  obtain ⟨_,c,_,cp,f⟩ := Growth.BeyondFour.interval.{u}
  exact Growth.FiniteCriteria.transfer (by norm_num : (4:ℝ) ≤ 40000001/10000000) cp
    (fun α ap ab => (f α ap ab).relative.toRelativeCertificate)

/-- A single constant for every finite group and every m. -/
theorem interval :
    ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 →
      ∀ {G : Type u} [Group G] [Finite G] {m : ℕ}, 0 < m → Bound G m → Scaled G m α d := by
  obtain ⟨d,s⟩ := uniform.{u}
  refine ⟨d,s.positive,?_⟩
  intro α ap ab G _ _ m pos b
  exact scaled (s.estimates α ap ab) pos b

/-- The ordinary unscaled estimates, including the original-generator
    denominator, hold whenever all composition factors are nonabelian. -/
theorem anabelian :
    ∃ d > (0:ℝ), ∀ α : ℝ, 0 < α → α ≤ 40000001/10000000 →
      ∀ {G : Type u} [Group G] [Finite G], Anabelian G → Ordinary G α d := by
  obtain ⟨d,s⟩ := uniform.{u}
  refine ⟨d,s.positive,?_⟩
  intro α ap ab G _ _ b
  exact unscaled (s.estimates α ap ab) b

/-- The endpoint diameter estimate for anabelian groups. -/
theorem relative_diameter :
    ∃ d > (0:ℝ), ∀ {G : Type u} [Group G] [Finite G], Anabelian G →
      ∀ A : Finset G, Subgroup.closure (A:Set G) = ⊤ →
      2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) →
      log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
        (d⁻¹*log ((Nat.card G:ℝ)/A.card))^(10000000/40000001:ℝ) := by
  obtain ⟨d,p,h⟩ := anabelian.{u}
  refine ⟨d,p,?_⟩
  rw [← Growth.CommonEstimates.reciprocal.1]
  intro G _ _ b
  exact (h (40000001/10000000) (by norm_num) le_rfl b).generators

end Growth.FiniteGroups
end
