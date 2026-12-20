/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcOrbit
public import PowerGap.SummandAdjust

/-! Separate conjugacy cells by the representative and the residual phase. -/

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


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {N : ℕ}

theorem ArcControl.cells (g : ArcControl E C J K r ((2:ℝ)^l)⁻¹ δ ρ)
    (m : Mesh J (a₀.image (turn W)) b₀)
    (c : ∀ U ∈ a₀, ∀ V ∈ a₀, (turn W U)⁻¹*turn W V ∈ C)
    (bound : ∀ U ∈ a₀, ∀ B : Finset a₀,
      (∀ V ∈ B, NearOn ((W*(U⁻¹*V.val))⁻¹*(U⁻¹*V.val*W)) 1 (r+r) (3*((2:ℝ)^l)⁻¹)) →
      B.card ≤ N) :
    a₀.card ≤ N * (2^((l+3)*2)*b₀.card) := by
  obtain ⟨f,w⟩ := m.assign
  let F := fun X : a₀ => f (turn W X.val)
  let R := fun X : a₀ => (F X)⁻¹*turn W X.val
  have v (X : a₀) := w _ (mem_image_of_mem (turn W) X.property)
  have h (X : a₀) (_ : X ∈ univ) : R X ∈ C := by
    have y : F X ∈ a₀.image (turn W) := m.subset (v X).1
    obtain ⟨U,b,e⟩ := mem_image.mp y
    unfold R
    rw [← e]
    exact c U b X.val X.property
  obtain ⟨u,cost,k⟩ := g.labels h (fun X _ => (v X).2)
  have z : (univ.image u ×ˢ b₀).card ≤ 2^((l+3)*2)*b₀.card := by
    rw [card_product]
    exact Nat.mul_le_mul_right _ cost
  rw [← Fintype.card_coe,← Finset.card_univ]
  refine le_trans ?_ (Nat.mul_le_mul_left N z)
  let code := fun X : a₀ => (u X,F X)
  refine card_le_mul_card_image_of_maps_to (f := code)
    (fun X _ => (show code X ∈ (univ.image u ×ˢ b₀) from
      mem_product.mpr ⟨mem_image_of_mem u (mem_univ X),(v X).1⟩)) _ ?_
  intro j _
  let B := univ.filter (fun X => code X = j)
  rcases eq_empty_or_nonempty B with e|ne
  · exact le_trans (congrArg Finset.card e).le (by simp)
  obtain ⟨X,hX⟩ := ne
  refine bound X X.property B (fun Y hY => near_conjugates ?_)
  have e := (mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm
  have f' : F X = F Y := congrArg Prod.snd e
  have a := k X (mem_univ _) Y (mem_univ _) (congrArg Prod.fst e)
  unfold R at a
  rw [f',mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at a
  exact a

end Sketch
end BGT.Gap.Power.Rotations
