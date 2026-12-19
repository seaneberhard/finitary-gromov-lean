/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayRounded

/-! A fibre of the rounded product projects injectively to its first coordinate and pays only a small loss in score. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 1200000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}
variable [DecidableEq (Rot E)] {g : Rot E × Rot E → Rot E}
   {s : Finset (Rot E × Rot E)}
theorem ray_bucket [Nontrivial E] (far : Apart a r) (fine : 2*δ ≤ r) (p : √(dR E)*δ ≤ ε)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P))
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ) (Z : Rot E) :
    (bucket a g Z).image Prod.fst ⊆ a ∧
    ((bucket a g Z).image Prod.fst).card = (bucket a g Z).card ∧
    ((bucket a g Z).Nonempty → (𝔼 x ∈ bucket a g Z, rayTest P a U x) ≤
      rayScore P ((bucket a g Z).image Prod.fst) + rayScore P a/10000 + 4*ε) := by
  have sub : bucket a g Z ⊆ a ×ˢ a := filter_subset _ _
  have z : ∀ x ∈ bucket a g Z, separation (x.1*U*x.2⁻¹) Z ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact cl x (sub e)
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
  refine (expect_le_expect (s := bucket a g Z) (g := fun x => rayFlatTest P a U Z x.1+4*ε)
    (fun i y => ray_round P start ((op_le_separation _ _).trans
      ((mul_le_mul_of_nonneg_left (z i y) (Real.sqrt_nonneg _)).trans p)))).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add_left q _

end Sketch
end BGT.Gap.Power.Rotations
