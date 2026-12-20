/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneBounds
public import PowerGap.LocalDescent

/-! Transferring the commutator estimate to all short words on the plane. -/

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

variable [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {F₀ : Finset (Rot P)} {σ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadows_word (a : ∀ X ∈ F₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (k : ℕ) (X : Rot P) (x : X ∈ F₀^k) :
    ∃ U ∈ D^k, Shadows P.subtypeₗᵢ U X (k*σ) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    rw [x]
    refine ⟨1,by simp,?_⟩
    intro v
    change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
    simp
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    obtain ⟨U,u,h⟩ := ih Y y
    obtain ⟨V,v,g⟩ := a Z z
    refine ⟨U*V,by rw [pow_succ]; exact mul_mem_mul u v,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact h.mul g

variable [Nontrivial E] {τ d : ℝ}

theorem PlaneBounds.gap (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (lift : ∀ X ∈ F₀^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ) :
    CentralGap F₀ k d τ := by
  intro X x close Y y
  obtain ⟨U,u,w⟩ := lift _ x
  obtain ⟨V,v,t⟩ := lift _ y
  exact p.move u v w t close

end Sketch
end BGT.Gap.Power.Rotations
