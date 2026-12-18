/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LiftTest
public import PowerGap.BalancedBasis

/-! The only additional input required by the adaptive count is a cap bound for one weak rotation alphabet at a time. No frame distribution or independence of the steps is assumed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 600001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} {s u : Finset I} {B : I → Rot F} {P : Finset (Rot F)} {S : Rot F}

variable [DecidableEq (Rot F)] [DecidableEq (Rot E)] {v : Fin m → F}

variable [Finite I]

structure WeakFamily (big : 600001 ≤ t) (k : ℕ) (u : Finset I) (B : I → Rot F) : Prop where
  rank : t^296248 ≤ finrank ℝ F
  room : finrank ℝ F + k*t^284928 ≤ t^300000
  size : 2^(finrank ℝ F*t^296248) ≤ price u B ((weak big).ρ k)
  rigid : NoSplitAfter u B (t^284928) (t^577417) ((weak big).ρ k) ((weak big).τ k)

def WeakObstruction (t : ℕ) : Prop :=
  ∃ (big : 600001 ≤ t) (I F : Type) (_ : Finite I) (_ : NormedAddCommGroup F)
    (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F) (_ : DecidableEq (Rot F))
    (k : ℕ) (u : Finset I) (B : I → Rot F),
    WeakFamily big k u B ∧ ¬ BasisDisperses big k (relatives u B)

omit [DecidableEq (Rot F)] in
theorem weak_nontrivial (big : 600001 ≤ t) (dim : t^296248 ≤ finrank ℝ F) : Nontrivial F :=
  finrank_pos_iff.mp ((pow_pos (by omega : 0 < t) _).trans_le dim)

theorem Counting.tests (h : Counting big L D s B k q j a c) (no : ¬ WeakObstruction t) :
    TestChoice t D L := by
  let := weak_nontrivial big h.block.rank
  intro m len v old b _ne high d H
  obtain ⟨u,sub,_,size,hard,slow⟩ := h.block.fix len.le v (fun i => (old i).le)
  have spread : BasisDisperses big k (relatives u B) := by
    by_contra bad
    exact no ⟨big,I,F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      k,u,B,⟨h.block.rank,h.block.room,size,hard⟩,bad⟩
  obtain ⟨basis,good⟩ := basis_balance high
  obtain ⟨M,small,ok⟩ := spread basis
  obtain ⟨i,hi,y⟩ := balanced_success big basis good small
  have p := basis.orthonormal.norm_eq_one i
  obtain ⟨U,e,z,w⟩ := h.one_test sub (ok i hi) p old slow d H
  exact ⟨basis i,p,U,e,z,y,w⟩

theorem weak_obstruction (p : CountingBlock t) : WeakObstruction t := by
  obtain ⟨big,I,E,F,f,e₁,e₂,e₃,d,f₁,f₂,f₃,g,L,D,s,B,k,q,j,a,c,h⟩ := p
  let := weak_nontrivial big h.block.rank
  let := L.injective.nontrivial
  by_contra no
  exact h.orbit.no_tests big h.dim h.one h.sym (h.tests no)

theorem from_weak (h : ∀ᶠ t : ℕ in atTop, ¬ WeakObstruction t) : RotationSaving :=
  from_counting (h.mono fun _ v r => v (weak_obstruction r))

universe u

theorem weak_necessary
    (bad : ¬∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c) :
    ∃ᶠ t : ℕ in atTop, WeakObstruction t :=
  fun h => bad (gain_of_rotations (from_weak h))

end Sketch
end BGT.Gap.Power.Rotations
