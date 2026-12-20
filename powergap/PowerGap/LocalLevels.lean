/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalPass

/-! The nested word tests and their behavior under restriction of the generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

def localLevel (f : ℕ → Rot E → Prop) (a₀ : ℕ → ℕ) (D : Finset (Rot E)) (j : ℕ) :=
  (D^(a₀ j)).filter (f j)

theorem level_mono (sub : T ⊆ D) : localLevel f a₀ T j ⊆ localLevel f a₀ D j := by
  intro U u
  obtain ⟨x,y⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨pow_subset_pow_left sub x,y⟩

theorem level_one (one : 1 ∈ D) (v : f j 1) : 1 ∈ localLevel f a₀ D j :=
  mem_filter.mpr ⟨one_mem_pow one,v⟩

theorem level_orbit (sym : D⁻¹ = D) (one : 1 ∈ D) (w : a₀ j+2 ≤ r) :
    orbitLetters D (localLevel f a₀ D j) ⊆ D^r :=
  (orbit_sub sym (show localLevel f a₀ D j ⊆ D^(a₀ j) from filter_subset _ _)).trans
    (pow_subset_pow_right one w)

def OrbitDecay (D : Finset (Rot E)) (f : ℕ → Rot E → Prop) (r h : ℕ) : Prop :=
  ∀ j < h, ∀ U ∈ D, ∀ V ∈ D, ∀ X ∈ D^r, f j X → ∀ Y ∈ D^r, f j Y →
    f (j+1) ⁅U*X*U⁻¹,V*Y*V⁻¹⁆

theorem OrbitDecay.step (sh : OrbitDecay C f r h) (d : D ⊆ C) (sym : D⁻¹ = D)
    (one : 1 ∈ D) (i : j < h) (w : a₀ j ≤ r) (next : 4*(a₀ j+2) ≤ a₀ (j+1))
    (x : X ∈ orbitLetters D (localLevel f a₀ D j))
    (y : Y ∈ orbitLetters D (localLevel f a₀ D j)) : ⁅X,Y⁆ ∈ localLevel f a₀ D (j+1) := by
  have sub := level_orbit (f := f) (a₀ := a₀) (j := j) sym one le_rfl
  refine mem_filter.mpr ⟨pow_subset_pow_right one next (bracket_charge sym (sub x) (sub y)),?_⟩
  obtain ⟨⟨U,A⟩,u,rfl⟩ := mem_image.mp x
  obtain ⟨⟨V,B⟩,v,rfl⟩ := mem_image.mp y
  obtain ⟨hu,a⟩ := mem_product.mp u
  obtain ⟨hv,b⟩ := mem_product.mp v
  obtain ⟨a₁,a₂⟩ := mem_filter.mp a
  obtain ⟨b₁,b₂⟩ := mem_filter.mp b
  have k : D^(a₀ j) ⊆ C^r := (pow_subset_pow_right one w).trans (pow_subset_pow_left d)
  exact sh j i U (d hu) V (d hv) A (k a₁) a₂ B (k b₁) b₂

end Sketch
end BGT.Gap.Power.Rotations
