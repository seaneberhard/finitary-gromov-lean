/- Growth project. Entry points for the variable-index argument. Apache-2.0. -/
module
public import PowerGap.UniformOrbit
public import PowerGap.UniformIndex
public import PowerGap.UniformConclusion
public import PowerGap.CadenceExact

@[expose] public noncomputable section
namespace Growth.Uniform
open BGT.Gap.Power BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Front
universe w
set_option exponentiation.threshold 4000000000

theorem starting_cover : Covers 27188000 74767000 := by
  obtain ⟨T,_,h⟩ := cadence_cover_unconditional
  exact ⟨T,h⟩

theorem cover_step : Step :=
  suffice known direct single_holds

theorem interval {α : ℝ} (h : α < 4) : Entire.{w} α :=
  interval_below starting_cover cover_step h

theorem common_below_four {α : ℝ} (ha : 0 < α) (h : α < 4) :
    ∃ c d, 0 < c ∧ 0 < d ∧
      ∀ β : ℝ, 0 < β → β ≤ α →
        Certificate.{w} β c ∧ Ratio.CompleteCertificate.{w} β d := by
  obtain ⟨c,d,f⟩ := interval.{w} h
  obtain ⟨g,r⟩ := f α ha le_rfl
  exact ⟨c,d,g.positive,r.toRelativeCertificate.positive,f⟩

theorem uniformly_below_four (ε : ℝ) (hp : 0 < ε) :
    ∃ T, TailBound.{w} (4-ε) T :=
  tail_of_intervals (fun _ h => interval.{w} h) ε hp

theorem uniform_rate :
    ∃ (ε : ℝ → ℝ) (T : ℝ), SharedRate.{w} ε T :=
  shared_rate_of_intervals (fun _ h => interval.{w} h)

theorem common_diameter_rate :
    ∃ (ρ : ℝ → ℝ) (Y : ℝ), DiameterRate.{w} ρ Y :=
  relative_diameter_limit (fun _ h => interval.{w} h)

end Growth.Uniform
end
