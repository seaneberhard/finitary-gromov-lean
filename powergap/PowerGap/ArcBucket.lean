/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcTrial

/-! The first coordinate identifies each pair after coarse rounding, and the score only uses the projected estimate. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {σ : ℝ}
variable {a b c : Finset (Rot E)}
variable [DecidableEq (Rot E)] {g : Rot E × Rot E → Rot E}

theorem arc_bucket [Nontrivial E] (far : Apart a σ) (fine : 2*δ ≤ σ)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P))
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ ∧
      ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ ε) (Z : Rot E) :
    (bucket a g Z).image Prod.fst ⊆ a ∧
    ((bucket a g Z).image Prod.fst).card = (bucket a g Z).card ∧
    ((bucket a g Z).Nonempty → (𝔼 x ∈ bucket a g Z, rayTest P a U x) ≤
      rayScore P ((bucket a g Z).image Prod.fst) + rayScore P a/20000 + 4*ε) := by
  have sub : bucket a g Z ⊆ a ×ˢ a := filter_subset _ _
  have z : ∀ x ∈ bucket a g Z, separation (x.1*U*x.2⁻¹) Z ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact (cl x (sub e)).1
  have inj := round_injective far fine U Z sub z
  have e : (bucket a g Z).image Prod.fst ⊆ a := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have ne : (bucket a g Z).Nonempty := ⟨x,w⟩
  have start : a.Nonempty := ⟨x.1,(mem_product.mp (sub w)).1⟩
  have q := ray_flat (ne.image Prod.fst) P Z small mix
  rw [expect_image inj] at q
  have u (i) (y : i ∈ bucket a g Z) :
      rayTest P a U i ≤ rayFlatTest P a U Z i.1 + 4*ε := by
    have b := (cl i (sub y)).2
    rw [(mem_filter.mp y).2] at b
    exact arc_round P start b
  refine (expect_le_expect (s := bucket a g Z) u).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add_left q _

end Sketch
end BGT.Gap.Power.Rotations
