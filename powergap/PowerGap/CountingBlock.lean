/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PartOrbit

/-! Remaining obstruction after the trace construction. The strong scalar list and all hypotheses on the moment design have disappeared. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 600001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

variable [DecidableEq (Rot F)] {u : Finset I} {B : I → Rot F}

structure Counting (big : 600001 ≤ t) (L : F →ₗᵢ[ℝ] E) (D : Finset (Rot E))
    (u : Finset I) (B : I → Rot F) (k q j : ℕ) (a c : Finset (Rot E)) : Prop where
  dim : finrank ℝ E ≤ t^300000
  one : 1 ∈ D
  sym : D⁻¹ = D
  orbit : PartOrbit L D t q j a c
  block : Weak big k u B
  lift : ∀ m : ℕ, ∀ V ∈ (relatives u B)^m, ∃ W ∈ D^m, Shadows L W V (2*(m:ℝ)*(weak big).δ k)

def CountingBlock (t : ℕ) : Prop :=
  ∃ (big : 600001 ≤ t) (I E F : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E) (_ : DecidableEq (Rot E))
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F)
    (_ : DecidableEq (Rot F)) (L : F →ₗᵢ[ℝ] E) (D : Finset (Rot E)) (u : Finset I)
    (B : I → Rot F) (k q j : ℕ) (a c : Finset (Rot E)), Counting big L D u B k q j a c

/-- Additional entropy and orbit hypotheses for the separate proof
using Gaussian tests. The growth theorem uses neither. -/
def RichDesignBlock (t : ℕ) : Prop :=
  ∃ (big : 600001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E), Ready big i h s B J K ∧
      2^(finrank ℝ E*t^293599) ≤ price s B ((weak big).ρ 0) ∧
      ∃ Q ν q, Design ν Q q t i h s B J K ∧
        ∃ j b c, RichOrbit (relatives s B) t q j b c

theorem counting_block (p : RichDesignBlock t) : CountingBlock t := by
  classical
  obtain ⟨big,I,E,f,e₁,e₂,e₃,d,i,h,s,R,J,K,r,l,Q,ν,q,m,e⟩ := p
  obtain ⟨k,F,f₁,f₂,f₃,u,B,L,T,sub,g,w⟩ := r.weak_block l
  obtain ⟨j,a,c,v⟩ := m.part_orbit L r e w.rank
  exact ⟨big,I,E,F,f,e₁,e₂,e₃,d,f₁,f₂,f₃,inferInstance,L,relatives s R,u,B,k,q,j,a,c,
    r.dim,Ready.has_one r,relatives_inv _ _,v,w,fun _ _ z => g.lift_relative sub z⟩

theorem from_counting (h : ∀ᶠ t : ℕ in atTop, ¬ CountingBlock t) :
    ∀ᶠ t : ℕ in atTop, ¬ RichDesignBlock t :=
  h.mono fun _ v r => v (counting_block r)

theorem counting_obstruction
    (bad : ∃ᶠ t : ℕ in atTop, RichDesignBlock t) :
    ∃ᶠ t : ℕ in atTop, CountingBlock t :=
  fun h => bad (from_counting h)

end Sketch
end BGT.Gap.Power.Rotations
