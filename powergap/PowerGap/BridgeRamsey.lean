/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JointCluster

/-! A finite Ramsey bound using a maximal set of mutually large inner products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical
set_option exponentiation.threshold 25000000

variable {I : Type} {s : Finset I} {H : I → I → ℝ} {a : ℝ} {R m : ℕ}

theorem find_neighbors (sym : ∀ x y, H x y = H y x)
    (bound : ∀ b ⊆ s, (∀ x ∈ b, ∀ y ∈ b, x ≠ y → a < H x y) → b.card ≤ R)
    (large : R*m < s.card) :
    ∃ x ∈ s, ∃ v ⊆ s, m ≤ v.card ∧ x ∉ v ∧ ∀ y ∈ v, H x y ≤ a := by
  let F (x y : I) : ℝ := if x = y then -a else -H x y
  have r (x y : I) : F x y = F y x := by
    by_cases eq : x = y
    · rw [eq]
    simp only [F,ite_eq_right eq,ite_eq_right (Ne.symm eq),sym x y]
  obtain ⟨b,sub,far,cov⟩ := score_net s F (-a) r (by intro x _; simp [F])
  have cap : b.card ≤ R := by
    apply bound _ sub
    intro x hx y hy ne
    simpa only [F,ite_eq_right ne,neg_lt_neg_iff] using far x hx y hy ne
  let A (x : I) := s.filter fun y => x ≠ y ∧ H x y ≤ a
  have k : ∃ x ∈ b, m ≤ (A x).card := by
    by_contra! bad
    have u : s ⊆ b.biUnion (fun x => insert x (A x)) := by
      intro y hy
      obtain ⟨x,hx,g⟩ := cov y hy
      refine mem_biUnion.mpr ⟨x,hx,mem_insert.mpr ?_⟩
      by_cases ne : x = y
      · exact Or.inl ne.symm
      exact Or.inr (mem_filter.mpr ⟨hy,ne,by simpa only [F,ite_eq_right ne,neg_le_neg_iff] using g⟩)
    apply large.not_ge
    refine (card_le_card u).trans (card_biUnion_le.trans ?_)
    have z := sum_le_sum (s := b)
      (f := fun x => (insert x (A x)).card) (g := fun _ => m) (fun x hx =>
        (card_insert_le _ _).trans (bad x hx))
    rw [sum_const,smul_eq_mul] at z
    exact z.trans (Nat.mul_le_mul_right _ cap)
  obtain ⟨x,hx,hi⟩ := k
  exact ⟨x,sub hx,A x,filter_subset _ _,hi,fun z => (mem_filter.mp z).2.1 rfl,
    fun y hy => (mem_filter.mp hy).2.2⟩

theorem ramsey_small (sym : ∀ x y, H x y = H y x)
    (bound : ∀ b ⊆ s, (∀ x ∈ b, ∀ y ∈ b, x ≠ y → a < H x y) → b.card ≤ R)
    (large : (R+1)^m ≤ s.card) :
    ∃ u ⊆ s, u.card = m ∧ ∀ x ∈ u, ∀ y ∈ u, x ≠ y → H x y ≤ a := by
  induction m generalizing s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    rw [pow_succ',add_mul,one_mul] at large
    have q : R*(R+1)^m < s.card := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) large
    obtain ⟨x,hx,v,hv,hg,miss,ok⟩ := find_neighbors sym bound q
    obtain ⟨u,hu,eq,sep⟩ := ih (s := v) (fun b hb => bound b (hb.trans hv)) hg
    refine ⟨insert x u,insert_subset hx (hu.trans hv),?_,?_⟩
    · rw [card_insert_of_notMem (fun e => miss (hu e)),eq]
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|h <;> rcases mem_insert.mp hj with rfl|k
    · exact (ne rfl).elim
    · exact ok _ (hu k)
    · rw [sym]; exact ok _ (hu h)
    exact sep _ h _ k ne

end Sketch
end BGT.Gap.Power.Rotations
