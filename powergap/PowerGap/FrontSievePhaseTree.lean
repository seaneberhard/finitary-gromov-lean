/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhaseFusion
public import Mathlib.Data.Finset.SDiff

/-! The binary comparison tree costs four operations per level. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

variable {D : Gauge G} {P : Blocks G B} {s r : Finset B} {K : ℕ}

def Offers (P : Blocks G B) (s : Finset B) (A : Finset G) (K : ℕ) :=
  ∀ i ∈ s, ∃ f : G → Fin (2^K), ∀ x ∈ A, ∀ y ∈ A,
    f x = f y → P.dev i (x⁻¹*y) ≤ 1/100

theorem Offers.sub (v : Offers P s A K) (e : r ⊆ s) :
    Offers P r A K := fun _ hi => v _ (e hi)

def stage (h : ℕ) := 1 + 4*h

theorem stage_succ (h : ℕ) : stage (h+1) = stage h + 4 := by unfold stage; omega

theorem cover_cost (j : 0 < J) (k : K ≤ H) :
    2*J*H+K ≤ full J H := by
  have h := below j H
  have a := Nat.mul_le_mul_right (2*J*H) (show 2 ≤ 2*J by omega)
  unfold full
  omega

theorem leaf (j : 0 < J) (k : K ≤ H) (a : Apart D η A)
    (large : 2^(full J H) ≤ A.card) (o : Offers P s A K) (small : s.card ≤ 1) :
    ∃ W, Cloud D η A 1 (2*J*H) W ∧ Quiet P s W (1/100) := by
  classical
  have price : 2^(2*J*H+K) ≤ A.card :=
    (Nat.pow_le_pow_right (by decide) (cover_cost j k)).trans large
  have pos := lt_of_lt_of_le (pow_pos (by decide) _) price
  rcases Nat.eq_zero_or_pos s.card with zero|positive
  · rw [card_eq_zero.mp zero]
    exact ⟨A,⟨(Reach.id A).mono (by decide),a,
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans price⟩,by simp [Quiet]⟩
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : s.card = 1)
  obtain ⟨f,p⟩ := o i (mem_singleton_self _)
  have cost : 2^(2*J*H)*Fintype.card (Fin (2^K)) ≤ A.card := by
    rw [Fintype.card_fin,← pow_add]
    exact price
  obtain ⟨T,sub,size,r,c⟩ := shared (fun x u => f x = u) (fun _ _ => ⟨_,rfl⟩)
    pos (by positivity) cost
  obtain ⟨W,w,z,count,support⟩ := translate (a.sub sub) ((Reach.id A).sub sub)
    (lt_of_lt_of_le (pow_pos (by decide) _) size)
  refine ⟨W,⟨w,z,count.symm ▸ size⟩,?_⟩
  intro i' hi u hu
  rw [mem_singleton] at hi
  subst i'
  obtain ⟨x,hx,y,hy,rfl⟩ := support u hu
  exact p x (sub hx) y (sub hy) ((c x hx).trans (c y hy).symm)

theorem split_set [DecidableEq B] (s : Finset B) (bound : s.card ≤ 2^(h+1)) :
    ∃ t ⊆ s, t.card ≤ 2^h ∧ (s \ t).card ≤ 2^h := by
  obtain ⟨r,sub,card⟩ := exists_subset_card_eq (min_le_left s.card (2^h))
  refine ⟨r,sub,card.le.trans (min_le_right _ _),?_⟩
  rw [card_sdiff_of_subset sub,card]
  rw [pow_succ] at bound
  omega

theorem tree (e : 0 ≤ η) (j : 0 < J) (k : K ≤ H) (a : Apart D η A)
    (large : 2^(full J H) ≤ A.card) (o : Offers P s A K) (count : s.card ≤ 2^h) :
    Failed D η A (stage h) J H ∨
    ∃ W, Cloud D η A (stage h) (2*J*H) W ∧ Quiet P s W (1/100) := by
  classical
  induction h generalizing s with
  | zero =>
    right
    exact leaf j k a large o (by simpa using count)
  | succ h ih =>
    rw [stage_succ]
    obtain ⟨r,rs,m,n⟩ := split_set s count
    rcases ih (o.sub rs) m with f|⟨U,u,x⟩
    · exact Or.inl (f.grow (by omega))
    rcases ih (o.sub sdiff_subset) n with f|⟨V,v,y⟩
    · exact Or.inl (f.grow (by omega))
    rcases merge e j a large u v x y with f|⟨Z,z,b⟩
    · exact Or.inl f
    rw [union_sdiff_of_subset rs] at b
    exact Or.inr ⟨Z,z,b.relax (by norm_num)⟩

end Phases
end Growth.Sieve
