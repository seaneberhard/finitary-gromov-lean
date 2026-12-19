/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscRows

/-! A finite system of continuous inequalities can be propagated once every weak solution improves to a strict solution. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

structure Fence (P Q : ℂ → Prop) : Prop where
  closed : IsClosed {z | P z}
  opened : IsOpen {z | Q z}
  include' : ∀ z, Q z → P z

variable {P Q P' Q' : ℂ → Prop}

theorem Fence.and (a : Fence P Q) (b : Fence P' Q') :
    Fence (fun z => P z ∧ P' z) (fun z => Q z ∧ Q' z) :=
  ⟨a.closed.inter b.closed,a.opened.inter b.opened,
    fun z v => ⟨a.include' z v.1,b.include' z v.2⟩⟩

theorem Fence.conjugate (a : Fence P Q) :
    Fence (fun z => P (conj z)) (fun z => Q (conj z)) :=
  ⟨a.closed.preimage Complex.continuous_conj,a.opened.preimage Complex.continuous_conj,
   fun z => a.include' (conj z)⟩

theorem Fence.travel (a : Fence P Q) (e : 0 ≤ ρ) (u : ℂ) (v : P 0)
    (r : ∀ s : ℝ, 0 ≤ s → s ≤ ρ → P (s*u) → Q (s*u)) : P (ρ*u) := by
  let L : Set ℂ := (fun s : ℝ => (s:ℂ)*u) '' Set.Icc (0:ℝ) ρ
  have conn : IsPreconnected L :=
    isPreconnected_Icc.image _ ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
  have all : L ⊆ {z | Q z} ∪ {z | P z}ᶜ := by
    rintro _ ⟨s,⟨x,y⟩,rfl⟩
    by_cases h : P (s*u)
    · exact Or.inl (r s x y h)
    exact Or.inr h
  have init : (L ∩ {z | Q z}).Nonempty := by
    refine ⟨0,⟨0,⟨le_rfl,e⟩,by simp⟩,?_⟩
    simpa using r 0 le_rfl e (by simpa)
  have q := conn.subset_left_of_subset_union a.opened a.closed.isOpen_compl
    (Set.disjoint_left.mpr fun z h f => f (a.include' z h)) all init
  exact a.include' _ (q ⟨ρ,⟨e,le_rfl⟩,rfl⟩)

def StrictRound (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  ∀ m ≤ N, ‖row N A m z‖ < mixedTail b m

theorem round_fence (N : ℕ) (A : MomentGrid) (b : Bool) :
    Fence (Round N A b) (StrictRound N A b) := by
  have cont (m : ℕ) : Continuous (fun z => ‖row N A m z‖) := by
    unfold row poly
    fun_prop
  constructor
  · simp only [Round,Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_le (cont m) continuous_const
  · have h : IsOpen (⋂ m ∈ range (N+1), {z | ‖row N A m z‖ < mixedTail b m}) :=
      isOpen_biInter_finset fun m _ => isOpen_lt (cont m) continuous_const
    simpa only [StrictRound,Set.ofPred_forall,mem_range,Nat.lt_succ_iff] using h
  exact fun _ f m u => (f m u).le

end Disc

end Sketch
end BGT.Gap.Power.Rotations
