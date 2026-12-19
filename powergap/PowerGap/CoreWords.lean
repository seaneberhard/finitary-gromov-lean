/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreTrace

/-! Short products remain close to a scalar. The scalar is fixed by testing one vector outside both exceptional subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [DecidableEq (Rot E)]

def CoreAccess (D : Finset (Rot E)) (J : E →L[ℝ] E) (H m : ℕ) (C : Finset (Rot E)) :=
  ∀ k ≤ m, ∀ V ∈ C^k, EarlyOrbit D J H 1 V

def CoreGuard (D : Finset (Rot E)) (J : E →L[ℝ] E) (H m : ℕ)
    (S : Finset I) (R : I → Rot E) :=
  ∃ C : Finset (Rot E), (∀ i ∈ S, ∀ j ∈ S, (R i)⁻¹ * R j ∈ C) ∧ CoreAccess D J H m C

omit [FiniteDimensional ℝ E] in
theorem CoreAccess.subset (p : CoreAccess D J H m C) {A : Finset (Rot E)} (sub : A ⊆ C) :
    CoreAccess D J H m A :=
  fun k hk V hV => p k hk V (pow_subset_pow_left sub hV)

omit [FiniteDimensional ℝ E] in
theorem CoreAccess.one (p : CoreAccess D J H m C) (pm : 0 < m) (v : V ∈ C) :
    EarlyOrbit D J H 1 V := p 1 pm V (by rwa [pow_one])

variable [Nontrivial E]
theorem CoreAccess.words (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (ph : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 ≤ η) (room : 8/H ≤ η^2)
    (dim : 4*r < finrank ℝ E)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η))
    (le : k ≤ m) (w : V ∈ C^k) :
    1/100 < bias J V ∧ NearOn V 1 r (5*k*η) := by
  induction k generalizing V with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    subst V
    refine ⟨?_,⊥,by simp,?_⟩
    · simp only [bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
      norm_num
    intro x _
    simp
  | succ k ih =>
    rw [pow_succ] at w
    obtain ⟨U,u,V,v,rfl⟩ := mem_mul.mp w
    have pk := p k (by omega) U u
    have pv := p.one (by omega) v
    obtain ⟨x,j⟩ := ih (by omega) u
    have hi := bias_step s nn tiny (b.upper U (pk.mem (by decide) ph) x)
      (b.upper V (pv.mem (by decide) ph) (base V v).1)
    have g := p (k+1) le (U*V) (by rw [pow_succ]; exact mul_mem_mul u v)
    obtain ⟨z,_,q⟩ := NearOn.arc s g b ph nn tiny few pos room hi
    refine ⟨hi,?_⟩
    rw [Nat.cast_succ,show 5*((k:ℝ)+1)*η = (5*(k:ℝ)*η+3*η)+2*η by ring]
    exact (j.mult (base V v).2).realign q s (by omega)

end Sketch
end BGT.Gap.Power.Rotations
