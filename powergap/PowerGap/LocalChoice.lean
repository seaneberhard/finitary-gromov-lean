/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMetric

/-! Choosing a large cell successively for several observations, without losing more than the product of the costs. -/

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
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}

def Tight (s : Finset I) (R : I → Rot E) (ρ : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ud (R i) (R j) ≤ ρ

def Shrink (s b : Finset I) (N : ℕ) : Prop :=
  b ⊆ s ∧ b.Nonempty ∧ s.card ≤ N*b.card

theorem Shrink.trans {f : Finset I} (h : Shrink s b N) (u : Shrink b f M) :
    Shrink s f (N*M) := by
  refine ⟨u.1.trans h.1,u.2.1,h.2.2.trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ u.2.2

theorem Tight.sub (p : Tight s R ρ) (h : b ⊆ s) : Tight b R ρ :=
  fun i hi j hj => p i (h hi) j (h hj)

theorem shrink_cost [Finite I] (h : s.Nonempty) (p : 0 ≤ ρ)
    (u : cost s (fun i => op (R i)) ρ ≤ N) :
    ∃ b, Shrink s b N ∧ Tight b R ρ := by
  obtain ⟨f,small,eq⟩ := realization s (fun i => op (R i)) ρ
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (h.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (small.trans u))
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  intro x hx y hy
  exact close_in_cell p eq _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem shrink_many (h : s.Nonempty) {J : Type} [DecidableEq J] {t : Finset J}
    (Y : J → I → Rot E)
    (cut : ∀ j ∈ t, ∀ v ⊆ s, v.Nonempty → ∃ b, Shrink v b N ∧ Tight b (Y j) ρ) :
    ∃ b, Shrink s b (N^t.card) ∧ ∀ j ∈ t, Tight b (Y j) ρ := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨s,⟨Subset.rfl,h,by simp⟩,by simp⟩
  | @insert j t hj ih =>
    obtain ⟨b,small,u⟩ := ih (fun k hk => cut k (mem_insert_of_mem hk))
    obtain ⟨a,sh,w⟩ := cut j (mem_insert_self _ _) b small.1 small.2.1
    rw [card_insert_of_notMem hj,pow_succ]
    refine ⟨a,small.trans sh,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl|m
    · exact w
    exact (u k m).sub sh.1

end Sketch
end BGT.Gap.Power.Rotations
