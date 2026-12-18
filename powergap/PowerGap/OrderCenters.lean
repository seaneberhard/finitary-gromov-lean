/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CircleBins

/-! A maximal separated set of approximate order tuples includes the identity. Its covering radius improves by the gap between orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {C : Type} {M H r l : ℕ} {x y : C → ℂ}

theorem Good.separate (p : Good H r x) (q : Good H l y) (a : r < l) (b : r ≤ M)
    (h : 128 ≤ H) : Apart M x y := by
  obtain ⟨i,hi⟩ := q.earlier r p.pos a
  have u := powers_lip (p.unit i).le (q.unit i).le r
  have g := (norm_sub_le_norm_sub_add_norm_sub ((y i)^r) ((x i)^r) 1)
  rw [norm_sub_rev ((y i)^r) ((x i)^r)] at g
  have d : 8/(H:ℝ) ≤ 1/16 := by
    have hp : (128:ℝ) ≤ H := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith : (0:ℝ) < H)]
    linarith
  refine ⟨i,?_⟩
  linarith only [hi,g,p.top i,d,u,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr b) (norm_nonneg (x i-y i))]

theorem Good.near (p : Good H r x) (q : Good H l y) (a : r ≤ M) (b : l ≤ M)
    (h : 128 ≤ H) (close : ¬ Apart M x y) : ∀ i, ‖x i-y i‖ ≤ 32/H := by
  have e : r = l := le_antisymm (le_of_not_gt fun v =>
    close (Std.Symm.symm _ _ (q.separate p v b h)))
    (le_of_not_gt fun v => close (p.separate q v a h))
  subst l
  intro i
  have d : (r:ℝ)*‖x i-y i‖ ≤ 1/2 := by
    have v : 32*(M:ℝ)*‖x i-y i‖ < 1 := lt_of_not_ge (fun w => close ⟨i,w⟩)
    linarith only [v,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr a) (norm_nonneg (x i-y i))]
  have g := (norm_sub_le_norm_sub_add_norm_sub ((x i)^r) 1 ((y i)^r))
  rw [norm_sub_rev 1] at g
  have t := g.trans (add_le_add (p.top i) (q.top i))
  refine (invert_power (p.unit i) (q.unit i) p.pos d).trans ?_
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem good_one (H : ℕ) : Good H 1 (1 : C → ℂ) := by
  refine ⟨by decide,by simp,?_,by intro j p q; omega⟩
  intro i
  simp
  positivity

structure Centers (H M : ℕ) (S : Finset (C → ℂ)) : Prop where
  one : 1 ∈ S
  valid : ∀ x ∈ S, ∃ r, r ≤ M ∧ Good H r x
  apart : (S : Set (C → ℂ)).Pairwise (Apart M)

theorem Centers.unit {S : Finset (C → ℂ)} (p : Centers H M S) (x : C → ℂ)
    (hx : x ∈ S) (i : C) : ‖x i‖ = 1 := by
  obtain ⟨_,_,g⟩ := p.valid x hx
  exact g.unit i

variable [Fintype C]

theorem Centers.bound {S : Finset (C → ℂ)} (p : Centers H M S) :
    S.card ≤ binCount M (Fintype.card C) :=
  count_bins S p.unit p.apart

theorem get_centers (C : Type) [Fintype C] (h : 128 ≤ H) (m : 0 < M) :
    ∃ S : Finset (C → ℂ), Centers H M S ∧
      ∀ r, 2 ≤ r → r ≤ M → ∀ x, Good H r x →
        ∃ y ∈ S, y ≠ 1 ∧ ∀ i, ‖x i-y i‖ ≤ 32/H := by
  let P (n : ℕ) := ∃ S : Finset (C → ℂ), Centers H M S ∧ S.card = n
  have a : Centers H M ({1} : Finset (C → ℂ)) := by
    refine ⟨by simp,?_,by simp⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨1,m,good_one _⟩
  obtain ⟨S,p,card⟩ := Nat.findGreatest_spec (P := P) a.bound ⟨_,a,rfl⟩
  refine ⟨S,p,?_⟩
  intro r rlow rhi x gx
  have ext : ∃ y ∈ S, ¬ Apart M x y := by
    by_contra! fail
    have n : x ∉ S := by
      intro hx
      obtain ⟨i,e⟩ := fail x hx
      norm_num at e
    have q : Centers H M (insert x S) := by
      refine ⟨mem_insert_of_mem p.one,?_,?_⟩
      · intro z hz
        rcases mem_insert.mp hz with eq|u
        · subst z; exact ⟨r,rhi,gx⟩
        exact p.valid z u
      rw [coe_insert]
      exact p.apart.insert_of_symm (fun y hy _ => fail y hy)
    have g := Nat.le_findGreatest (P := P) q.bound ⟨_,q,rfl⟩
    rw [card_insert_of_notMem n,← card] at g
    omega
  obtain ⟨y,hy,cl⟩ := ext
  obtain ⟨l,le,gy⟩ := p.valid y hy
  refine ⟨y,hy,?_,gx.near gy rhi le h cl⟩
  rintro rfl
  exact cl (Std.Symm.symm _ _ ((good_one H).separate gx (by omega) m h))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
