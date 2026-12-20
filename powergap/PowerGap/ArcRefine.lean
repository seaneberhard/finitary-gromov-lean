/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcMesh
public import PowerGap.ArcRep

/-! Record just one scalar phase per long word, and thin the short family without any phase cost. -/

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

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}


theorem Mesh.refine (p : Mesh J a₀ b₀) (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (c : ∀ U ∈ a₀, ∀ V ∈ a₀, U⁻¹*V ∈ C) :
    ∃ c₀ ⊆ a₀, c₀.card ≤ 2^((l+3)*2)*b₀.card ∧
      ∀ X ∈ a₀, ∃ Y ∈ c₀, NearOn (Y⁻¹*X) 1 (r+r) (3*((2:ℝ)^l)⁻¹) := by
  obtain ⟨f,w⟩ := p.assign
  let B := fun X : a₀ => (f X.val)⁻¹*X.val
  have h (X : a₀) (_ : X ∈ univ) : B X ∈ C :=
    c _ (p.subset (w X X.property).1) _ X.property
  obtain ⟨u,cost,k⟩ := g.labels h (fun X _ => (w X X.property).2)
  obtain ⟨a,v,b,t⟩ := paired_reps f u (fun X hx => (w X hx).1) cost
  refine ⟨a,v,b,fun X hx => ?_⟩
  obtain ⟨Y,y,b',e⟩ := t ⟨X,hx⟩
  have l := k Y (mem_univ _) ⟨X,hx⟩ (mem_univ _) e
  unfold B at l
  simp only [b',mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at l
  exact ⟨Y,y,l⟩

omit [Nontrivial E] in
theorem Mesh.thin (p : Mesh J a₀ b₀) (g : ArcControl E C J K r η δ ρ)
    (c : ∀ U ∈ b₀, ∀ V ∈ b₀, U⁻¹*V ∈ C) :
    ThinFamily b₀ id J := by
  obtain ⟨_,_,_,_,_,u,b,z⟩ := g.access
  intro X hx Y hy v
  exact b.small ((u.one z.steps (c X hx Y hy)).mem (by decide) z.powers) z.nn z.tiny
    (p.low X hx Y hy v)

end Sketch
end BGT.Gap.Power.Rotations
