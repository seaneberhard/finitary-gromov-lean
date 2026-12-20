/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcBucket
public import PowerGap.AscentPrecision

/-! The fibre estimate with separate error tolerances for injectivity and for the score. -/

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

theorem arc_ascent [Nontrivial E] {G K : ℕ} (h : a.Nonempty) (far : Apart a σ)
    (fine : 2*δ ≤ σ) (ep : 0 < ε)
    (start : 10^6*ε ≤ rayScore P a)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (rayMean P a*op U*adjoint (rayMean P a))‖^2 +
      ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P))
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ ∧
      ‖(op (x.1*U*x.2⁻¹)-op (g x))*rayMean P a‖ ≤ ε)
    (into : ∀ x ∈ a ×ˢ a, g x ∈ c) (k : 0 < K)
    (budget : c.card^2 ≤ G*(a ×ˢ a).card) (pay : 10*G/K ≤ 10*ε) :
    ∃ b ⊆ a, b.Nonempty ∧ c.card ≤ K*b.card ∧
      (15999/8000)*rayScore P a ≤ rayScore P b := by
  have trial := ray_cross_bound h P small ((le_add_of_nonneg_right (sq_nonneg _)).trans mix)
  have cell := arc_bucket far fine small ((le_add_of_nonneg_left (sq_nonneg _)).trans mix) cl
  let y := (2-1/15000)*rayScore P a
  have yp : 0 ≤ y := by unfold y;linarith only [ep,start]
  have m : y + 10*G/K < 𝔼 x ∈ a ×ˢ a, rayTest P a U x := by
    unfold y
    linarith only [ep,start,pay,trial]
  have bound (Z : Rot E) (_ : Z ∈ c) (ne : (bucket a g Z).Nonempty) :
      (𝔼 x ∈ bucket a g Z, rayTest P a U x) ≤ 10 := by
    have n := (ray_score_le P _).trans (meanScore_le (ne.image Prod.fst))
    have l := (ray_score_le P _).trans (meanScore_le h)
    exact ((cell Z).2.2 ne).trans (by linarith only [n,l,start])
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into k budget yp bound m
  obtain ⟨sub,card,ub⟩ := cell Z
  refine ⟨(bucket a g Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp,start,ep]

end Sketch
end BGT.Gap.Power.Rotations
