/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneWords

/-! Passing to a symmetric alphabet and its corresponding original words. -/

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

variable [DecidableEq (Rot E)] {T₀ : Finset (Rot E)}

def addInverses (C : Finset (Rot E)) := insert 1 (C ∪ C⁻¹)

omit [FiniteDimensional ℝ E] in
theorem addInverses_properties (C : Finset (Rot E)) :
    1 ∈ addInverses C ∧ (addInverses C)⁻¹ = addInverses C ∧ C ⊆ addInverses C := by
  refine ⟨mem_insert_self _ _,?_,fun X h => mem_insert_of_mem
    (mem_union.mpr (Or.inl h))⟩
  ext X
  simp only [addInverses,Finset.mem_inv,mem_insert,mem_union]
  constructor
  · rintro ⟨V,h,rfl⟩
    rcases h with rfl|v|⟨W,w,rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨V,v,rfl⟩)
    · rw [inv_inv]
      exact Or.inr (Or.inl w)
  rintro (rfl|v|⟨V,v,rfl⟩)
  · exact ⟨1,Or.inl rfl,inv_one⟩
  · exact ⟨X⁻¹,Or.inr (Or.inr ⟨X,v,rfl⟩),inv_inv _⟩
  exact ⟨V,Or.inr (Or.inl v),rfl⟩

omit [FiniteDimensional ℝ E] in
theorem addInverses_inside {H : Subgroup (Rot E)} (sub : ∀ X ∈ C, X ∈ H) :
    ∀ X ∈ addInverses C, X ∈ H := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact H.one_mem
  rcases mem_union.mp x with x|x
  · exact sub _ x
  obtain ⟨V,v,rfl⟩ := Finset.mem_inv.mp x
  exact H.inv_mem (sub _ v)

variable [DecidableEq (Rot P)] {C₀ : Finset (Rot P)}

omit [FiniteDimensional ℝ E] in
theorem addInverses_lift (one : 1 ∈ D) (sym : D⁻¹ = D) (nn : 0 ≤ δ)
    (a : ∀ X ∈ C₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X δ) :
    ∀ X ∈ addInverses C₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X δ := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · refine ⟨1,one,fun v => ?_⟩
    change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  rcases mem_union.mp x with x|x
  · exact a _ x
  obtain ⟨Y,y,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨U,u,h⟩ := a Y y
  have b := Finset.mem_inv.mpr (show ∃ V ∈ D, V⁻¹ = U⁻¹ from ⟨U,u,rfl⟩)
  rw [sym] at b
  exact ⟨U⁻¹,b,h.symm⟩

end Sketch
end BGT.Gap.Power.Rotations
