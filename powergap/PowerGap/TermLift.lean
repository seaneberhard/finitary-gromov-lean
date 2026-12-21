/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermBoth
public import PowerGap.PlaneLetters

/-! Track the action and the negligible complementary action along the very same words. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {F₀ G₀ : Finset (Rot P)}

omit [FiniteDimensional ℝ E]

theorem both_inverses (one : 1 ∈ D) (sym : D⁻¹ = D) (nn : 0 ≤ ε)
    (a : ∀ X ∈ F₀, ∃ U ∈ D, Both P U X 1 ε) :
    ∀ X ∈ addInverses F₀, ∃ U ∈ D, Both P U X 1 ε := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,one,Both.one P nn⟩
  rcases mem_union.mp x with x|x
  · exact a _ x
  obtain ⟨V,v,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨U,u,z⟩ := a _ v
  exact ⟨U⁻¹,sym ▸ Finset.mem_inv.mpr ⟨U,u,rfl⟩,by simpa only [inv_one] using z.inv⟩

theorem both_words (a : ∀ X ∈ F₀, ∃ U ∈ D, Both P U X 1 ε)
    (k : ℕ) (X : Rot P) (x : X ∈ F₀^k) :
    ∃ U ∈ D^k, Both P U X 1 (k*ε) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,by rw [x];exact Both.one P (by simp)⟩
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    obtain ⟨U,u,h⟩ := ih Y y
    obtain ⟨V,v,g⟩ := a Z z
    refine ⟨U*V,by rw [pow_succ];exact mul_mem_mul u v,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    simpa only [mul_one] using h.mul g

theorem both_alphabet (one : 1 ∈ T) (sym : T⁻¹ = T) (nn : 0 ≤ ε)
    (a : ∀ X ∈ F₀, ∃ U ∈ T, Both P U X 1 ε)
    (inside : T^k ⊆ D) (length : (k:ℝ)*ε ≤ σ) :
    ∀ X ∈ (addInverses F₀)^k, ∃ U ∈ D, Both P U X 1 σ := by
  intro X x
  obtain ⟨U,u,f⟩ := both_words (both_inverses one sym nn a) _ _ x
  exact ⟨U,inside u,f.mono length⟩

end Sketch
end BGT.Gap.Power.Rotations
