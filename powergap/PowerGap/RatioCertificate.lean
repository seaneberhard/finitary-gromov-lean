/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioUniverse
public import PowerGap.Both

/-! The relative conclusions use one coefficient for every marking and every radius in the indicated ranges. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {F : Type} [Group F]
  {α β c R : ℝ} {n : ℕ}

/-- The relative criterion and its two lower bounds. -/
structure RelativeCertificate (α c : ℝ) : Prop where
  positive : 0 < c
  small : ∀ {G : Type u} [Group G] (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ {R : ℝ}, 2 ≤ R → logRatio A R ≤ c*(log R)^α → Result A R

theorem Full.certificate (h : Full α c) (cp : 0 < c) (bp : 0 < β)
    (le : β ≤ α) : RelativeCertificate.{u} β c :=
  ⟨cp,fun A top _ hr cap => h.result bp le A top hr cap⟩

theorem Result.short {A : Finset G} (s : Result A R) (hr : 1024 ≤ R) :
    SeriesAt (ball A (R^(1/10:ℝ))) ⊤ := by
  have w := s.series
  rw [witness_eq hr] at w
  simpa [ball,tenth] using w

theorem RelativeCertificate.growth (h : RelativeCertificate.{u} α c)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (nv : ¬ Group.IsVirtuallyNilpotent G) (hr : 2 ≤ R) :
    c*(log R)^α < logRatio A R :=
  lt_of_not_ge (fun cap => nv (h.small A top hr cap).virtual)

theorem RelativeCertificate.simple [IsSimpleGroup G] (h : RelativeCertificate.{u} α c)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (na : ¬ IsMulCommutative G) (hr : 2 < R)
    (endpt : R ≤ ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    c*(log R)^α < logRatio A R := by
  apply lt_of_not_ge
  intro cap
  have all := (h.small A top hr.le cap).series.simple na rfl
  exact (witness_lt hr).not_ge (endpt.trans (diam_of_cover A (Nat.cast_nonneg _) all))

end BGT.Gap.Power.Ratio
