/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermCorrect
public import PowerGap.LocalQuadratic

/-! Word estimates for corrected rotations preserving the distinguished plane. -/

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

omit [FiniteDimensional ℝ E]

theorem ud_pair_bound (h : ud U X ≤ ε) (k : ud V Y ≤ δ) :
    ud (U*V) (X*Y) ≤ ε+δ := by
  have a := ud.tri (U*V) (X*V) (X*Y)
  rw [ud.right,ud.left X V Y] at a
  exact a.trans (add_le_add h k)

structure MatchWord (D : Finset (Rot E)) (P : Submodule ℝ E) (L : Rot P)
    (X : Rot E) (ε δ : ℝ) : Prop where
  left : X ∈ halfGroup P
  right : X ∈ halfGroup Pᗮ
  lift : ∃ U ∈ D, ud U X ≤ ε
  align : ce (actionAt P X) L ≤ ε
  short : ud (actionAt Pᗮ X) 1 ≤ δ

variable [DecidableEq (Rot E)]

theorem MatchWord.mul
    (a : MatchWord D P L X ε δ) (b : MatchWord S P L Y σ τ) :
    MatchWord (D*S) P L (X*Y) (ε+σ) (δ+τ) := by
  obtain ⟨U,u,x⟩ := a.lift
  obtain ⟨V,v,y⟩ := b.lift
  refine ⟨(halfGroup P).mul_mem a.left b.left,(halfGroup Pᗮ).mul_mem a.right b.right,
    ⟨U*V,mul_mem_mul u v,ud_pair_bound x y⟩,?_,?_⟩
  · rw [(half_action P).mul () a.left b.left]
    exact (ce.mul _ _ _).trans (add_le_add a.align b.align)
  rw [(half_action Pᗮ).mul () a.right b.right]
  exact (ud.unit_mul _ _).trans (add_le_add a.short b.short)

theorem match_words (a : ∀ X ∈ S, MatchWord D P L X ε δ)
    (k : ℕ) (X : Rot E) (x : X ∈ S^k) : MatchWord (D^k) P L X (k*ε) (k*δ) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    subst X
    refine ⟨Subgroup.one_mem _,Subgroup.one_mem _,⟨1,by simp,by simp [ud]⟩,?_,?_⟩
    · rw [(half_action P).unit ()]
      simp [ce,ud]
    rw [(half_action Pᗮ).unit ()]
    simp [ud]
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (ih _ y).mul (a _ z)

end Sketch
end BGT.Gap.Power.Rotations
