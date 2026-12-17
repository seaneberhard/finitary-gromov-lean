/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Universe
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-! Word balls and Mathlib's undirected Cayley diameter. Letters
may contain the identity and need not include their inverses. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {A : Finset G} {R T : ℝ}

theorem ball_mono (A : Finset G) (le : R ≤ T) : ball A R ⊆ ball A T := by
  classical
  exact pow_subset_pow_right (mark_unit A) (Nat.floor_mono le)

theorem ball_pos (A : Finset G) (R : ℝ) : 0 < ((ball A R).card:ℝ) := by
  classical
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem_pow (mark_unit A)⟩)

theorem ball_two [Nontrivial G] (top : Subgroup.closure (A:Set G) = ⊤) (big : 1 ≤ R) :
    2 ≤ ((ball A R).card:ℝ) := by
  classical
  have some : ∃ g ∈ A, g ≠ 1 := by
    by_contra! h
    have c : Subgroup.closure (A:Set G) ≤ ⊥ := (Subgroup.closure_le _).mpr
      (fun x hx => Subgroup.mem_bot.mpr (h x hx))
    exact bot_ne_top (top_unique (top ▸ c : (⊤ : Subgroup G) ≤ ⊥))
  obtain ⟨g,hg,ne⟩ := some
  have inc : ({g,1} : Finset G) ⊆ marking A := insert_subset (mark_sub A hg)
    (singleton_subset_iff.mpr (mark_unit A))
  have b : marking A ⊆ ball A R := by
    have k := pow_subset_pow_right (mark_unit A) (Nat.floor_pos.mpr big)
    simpa only [pow_one,ball] using k
  have lo : 2 ≤ (ball A R).card := by simpa [ne] using card_le_card (inc.trans b)
  exact_mod_cast lo

theorem walk_of_ball (A : Finset G) (x y : G) (h : x⁻¹*y ∈ ball A R) :
    ∃ p : (SimpleGraph.mulCayley (A : Set G)).Walk x y, p.length ≤ ⌊R⌋₊ := by
  classical
  let Γ := SimpleGraph.mulCayley (A:Set G)
  have step (x : G) (a : G) (ha : a ∈ marking A) (ne : x ≠ x*a) : Γ.Adj x (x*a) := by
    apply (SimpleGraph.mulCayley_adj (s := (A:Set G)) x (x*a)).mpr
    rw [inv_mul_cancel_left,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    refine ⟨ne,?_⟩
    unfold marking at ha
    rcases mem_insert.mp ha with rfl|h'
    · exact False.elim (ne (mul_one _).symm)
    rcases mem_union.mp h' with h|h
    · exact .inl h
    obtain ⟨g,hg,rfl⟩ := mem_inv.mp h
    exact .inr (by rw [inv_inv]; exact hg)
  have build (n : ℕ) (x : G) (m : x⁻¹*y ∈ (marking A)^n) :
      ∃ p : Γ.Walk x y, p.length ≤ n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,Finset.mem_one,inv_mul_eq_one] at m
      subst x
      exact ⟨.nil,by simp⟩
    | succ n ih =>
      rw [pow_succ'] at m
      obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp m
      have tail : (x*a)⁻¹*y ∈ (marking A)^n := by
        rwa [mul_inv_rev,mul_assoc,← e,inv_mul_cancel_left]
      by_cases q : x = x*a
      · rw [← q] at tail
        obtain ⟨p,le⟩ := ih x tail
        exact ⟨p,le.trans (Nat.le_succ _)⟩
      obtain ⟨p,le⟩ := ih _ tail
      exact ⟨.cons (step _ _ ha q) p,by rw [SimpleGraph.Walk.length_cons]; exact Nat.succ_le_succ le⟩
  exact build _ x h

theorem diam_of_cover (A : Finset G) (pos : 0 ≤ R) (cover : ∀ x, x ∈ ball A R) :
    ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤ R := by
  obtain ⟨x,y,e⟩ := SimpleGraph.exists_dist_eq_diam (G := SimpleGraph.mulCayley (A:Set G))
  obtain ⟨p,h⟩ := walk_of_ball A x y (cover _)
  rw [← e]
  exact (Nat.cast_le.mpr ((SimpleGraph.dist_le p).trans h)).trans (Nat.floor_le pos)

theorem ball_le_order [Finite G] (A : Finset G) (R : ℝ) :
    log ((ball A R).card:ℝ) ≤ log (Nat.card G:ℝ) := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact log_le_log (ball_pos A R) (Nat.cast_le.mpr (card_le_univ _))

end BGT.Gap.Power
