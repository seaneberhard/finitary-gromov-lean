/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GatherPair

/-! A second commutator recovers the size of the family at each binary join. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
  {w h d M : ℕ}


variable [Nontrivial E] [DecidableEq J]
variable {M₀ : ℕ}

/-- The same probe list size and the same reserve of separated elements can be used
at every height. The accuracy and word length change by a factor at most w on each use. -/
structure KernelBudget (C S : Finset (Rot E)) (l w N : ℕ) (η : ℝ) : Prop where
  unit : 1 ∈ C
  sym : C⁻¹ = C
  pos : 0 ≤ η
  enough : 4 ≤ w
  inside : S ⊆ C
  separated : UDSeparated S η
  tests : ∃ (p j m : ℕ) (ε : ℝ), 1 ≤ p ∧ 4*p ≤ w ∧ η+η ≤ ε ∧
    ProbeCost E p j ε 1 ∧ SparseWords C l η m ∧ 0 < m ∧
    (2^(112*finrank ℝ E)*m)^j*(2^(112*finrank ℝ E)*m) ≤ N ∧
    N^j*(2^(112*finrank ℝ E)*m) < S.card

theorem SparseWords.join (h : SparseWords C l η m) (pr : ProbeCost E p j ε 1)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (pos : 0 ≤ η) (small : η+η ≤ ε)
    (hp : 1 ≤ p) (len : 4*p ≤ w)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (time : r*w ≤ l)
    (a : Gather P b C r σ η (2^(112*finrank ℝ E)*m))
    (t : Gather P c C r σ η (N^j*(2^(112*finrank ℝ E)*m))) (high : 0 < N) :
    Gather P (b ∪ c) C (r*w) (w*σ) η N := by
  obtain ⟨A,u,v,g⟩ := a
  obtain ⟨B,x,y,z⟩ := t
  have d : r+r ≤ l := by
    rw [← mul_two]
    exact (Nat.mul_le_mul_left r (by omega : 2 ≤ w)).trans time
  have e : A ⊆ C^l := u.trans ((filter_subset _ _).trans
    (pow_subset_pow_right one (by omega : r ≤ l)))
  obtain ⟨X,f,T,i,k,big⟩ := h.grow pr one sym pos small e v
    (x.trans (filter_subset _ _)) y d high g z
  refine ⟨T,?_,k,big⟩
  intro Z q
  obtain ⟨Y,j₁,rfl⟩ := mem_image.mp (i q)
  exact near_pair act sub one sym err hp len u f (x j₁)

omit [Nontrivial E] [DecidableEq J] [FiniteDimensional ℝ E] in
theorem Gather.lower (a : Gather P b C r σ η N) (le : M ≤ N) :
    Gather P b C r σ η M := by
  obtain ⟨A,x,y,z⟩ := a
  exact ⟨A,x,y,le.trans_lt z⟩

theorem KernelBudget.step (v : KernelBudget C S l w N η)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (rp : 1 ≤ r) (time : r*w*w ≤ l)
    (a : Gather P b C r σ η N) (t : Gather P c C r σ η N) :
    Gather P (b ∪ c) C (r*w*w) (w*(w*σ)) η N := by
  obtain ⟨p,j,m,ε,hp,len,small,pr,h,mp,rate,rich⟩ := v.tests
  have wp : 1 ≤ w := by omega
  have rw₁ : r ≤ r*w := by simpa using Nat.mul_le_mul_left r wp
  have rw₂ : r*w ≤ r*w*w := by simpa using Nat.mul_le_mul_left (r*w) wp
  let L := 2^(112*finrank ℝ E)*m
  have lp : 0 < L := by unfold L; positivity
  have ln : L ≤ N := (Nat.le_mul_of_pos_left _ (pow_pos lp j)).trans rate
  have g := h.join pr v.unit v.sym v.pos small hp len act sub err (rw₂.trans time)
    (a.lower ln) (t.lower rate) lp
  have f : Gather P ∅ C (r*w) (w*σ) η (N^j*L) := by
    refine ⟨S,?_,v.separated,rich⟩
    intro X x
    refine mem_filter.mpr ⟨?_,fun i u => (notMem_empty i u).elim⟩
    exact pow_subset_pow_right v.unit (rp.trans rw₁) (by rw [pow_one];exact v.inside x)
  have end₁ := h.join pr v.unit v.sym v.pos small hp len act sub
    (by positivity) time g f (lp.trans_le ln)
  rwa [union_empty] at end₁

end Sketch
end BGT.Gap.Power.Rotations
