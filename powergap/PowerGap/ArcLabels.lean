/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelControl
public import PowerGap.Labels

/-! A phase label per point, with a common estimate on equal-label pairs in the same coarse cell. -/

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

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


theorem ArcControl.labels [Finite I] (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (a : ∀ i ∈ S, R i ∈ C) (w : ∀ i ∈ S, 1/100 < bias J (R i)) :
    ∃ f : I → ℕ, (S.image f).card ≤ 2^((l+3)*2) ∧ ∀ i ∈ S, ∀ j ∈ S, f i = f j →
      NearOn ((R i)⁻¹ * R j) 1 (r+r) (3*((2:ℝ)^l)⁻¹) := by
  have e (i : I) : ∃ z : ℂ, i ∈ S → ‖z‖ = 1 ∧
      NearOn (R i) (scaleMatrix J z) r ((2:ℝ)^l)⁻¹ := by
    by_cases hi : i ∈ S
    · obtain ⟨u,s,c⟩ := g.phase (a i hi) (w i hi)
      exact ⟨u,fun _ => ⟨s,c⟩⟩
    exact ⟨0,fun p => (hi p).elim⟩
  choose z h using e
  have b := unit_family_cost S z (fun i hi => (h i hi).1.le) l
  rw [Complex.finrank_real_complex] at b
  obtain ⟨f,num,col⟩ := realization S z ((2:ℝ)^l)⁻¹
  refine ⟨f,num.trans b,fun i hi j hj hj' => ?_⟩
  exact (h i hi).2.translate (h j hj).2 g.scalar (close_in_cell g.nonneg col i hi j hj hj')

theorem ArcControl.clique [Finite I] (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (a : ∀ i ∈ S, R i ∈ C) (w : ∀ i ∈ S, 1/100 < bias J (R i))
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ < separation (R i) (R j)) :
    S.card ≤ 2^((l+3)*2) := by
  obtain ⟨f,b,h⟩ := g.labels a w
  have inj : Set.InjOn f S := fun i hi j hj e =>
    Classical.byContradiction fun v => (sep i hi j hj v).not_ge (g.near (h i hi j hj e))
  rwa [card_image_of_injOn inj] at b

end Sketch
end BGT.Gap.Power.Rotations
