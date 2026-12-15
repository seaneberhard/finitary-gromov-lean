import Vtlean.Finitary.WordBalls
import Mathlib.GroupTheory.Index

/-! # Finite cells, short quotients, and a finite-index subgroup

This is the combinatorial part of the box principle. A cell assignment is an
actual map to a finite type. No algebraic compatibility of that map is required.
-/

open scoped Pointwise

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- A finite increasing sequence of occupied cells stabilizes by its cardinal bound. -/
theorem exists_occupied_cells_stable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset G) (c : G → ι) :
    ∃ i ≤ Fintype.card ι,
      (wordBall S i).image c = (wordBall S (i + 1)).image c := by
  by_contra h
  push Not at h
  have hstep (i : ℕ) (hi : i ≤ Fintype.card ι) :
      ((wordBall S i).image c).card < ((wordBall S (i + 1)).image c).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.image_subset_image (wordBall_mono S (Nat.le_succ i)), h i hi⟩)
  have hgrowth : ∀ j ≤ Fintype.card ι + 1, j ≤ ((wordBall S j).image c).card := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
        intro hj
        have := ih (by omega)
        have := hstep j (by omega)
        omega
  have := hgrowth (Fintype.card ι + 1) le_rfl
  have := Finset.card_le_univ ((wordBall S (Fintype.card ι + 1)).image c)
  omega

/-- Covering one more ball than the representatives occupy covers every group element. -/
theorem group_cover_of_ball_cover (S T : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (H : Subgroup G) {i : ℕ} (hT : T ⊆ wordBall S i)
    (hcover : ∀ g ∈ wordBall S (i + 1), ∃ t ∈ T, t⁻¹ * g ∈ H) :
    ∀ g : G, ∃ t ∈ T, t⁻¹ * g ∈ H := by
  have hballs : ∀ j, ∀ g ∈ wordBall S j, ∃ t ∈ T, t⁻¹ * g ∈ H := by
    intro j
    induction j with
    | zero =>
        intro g hg
        exact hcover g (wordBall_mono S (Nat.zero_le _) hg)
    | succ j ih =>
        intro g hg
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp
          (show g ∈ insert 1 S * wordBall S j by simpa [wordBall, pow_succ'] using hg)
        obtain ⟨t, ht, htb⟩ := ih b hb
        have hat : a * t ∈ wordBall S (i + 1) := by
          have ha1 : a ∈ wordBall S 1 := by simpa [wordBall] using ha
          simpa only [Nat.add_comm] using wordBall_mul_mem S ha1 (hT ht)
        obtain ⟨u, hu, huat⟩ := hcover (a * t) hat
        refine ⟨u, hu, ?_⟩
        simpa only [mul_assoc, mul_inv_cancel_left] using H.mul_mem huat htb
  intro g
  obtain ⟨j, hj⟩ := exists_mem_wordBall S hsym hgen g
  exact hballs j g hj

omit [DecidableEq G] in
/-- A concrete finite transversal bound proves finiteness as well as the numeric index bound.
This avoids interpreting mathlib's zero index for an infinite quotient as a bound. -/
theorem finiteIndex_of_finite_cover (T : Finset G) (H : Subgroup G)
    (hcover : ∀ g : G, ∃ t ∈ T, t⁻¹ * g ∈ H) :
    H.FiniteIndex ∧ H.index ≤ T.card := by
  let f : T → G ⧸ H := fun t => QuotientGroup.mk t.val
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨t, ht, htg⟩ := hcover g
    exact ⟨⟨t, ht⟩, QuotientGroup.eq.mpr htg⟩
  let : Finite (G ⧸ H) := Finite.of_surjective f hf
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  simpa only [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_surjective f hf

/-- All same-cell quotients at two adjacent word radii. -/
def cellQuotients {ι : Type*} [DecidableEq ι] (S : Finset G) (c : G → ι) (i : ℕ) : Finset G :=
  (((wordBall S i).product (wordBall S (i + 1))).filter
    (fun p => c p.1 = c p.2)).image (fun p => p.1⁻¹ * p.2)

theorem mem_cellQuotients {ι : Type*} [DecidableEq ι]
    (S : Finset G) (c : G → ι) (i : ℕ) (s : G) :
    s ∈ cellQuotients S c i ↔
      ∃ a ∈ wordBall S i, ∃ b ∈ wordBall S (i + 1), c a = c b ∧ a⁻¹ * b = s := by
  simp only [cellQuotients, Finset.mem_image, Finset.mem_filter, Prod.exists]
  aesop

theorem cellQuotients_subset_wordBall {ι : Type*} [DecidableEq ι]
    (S : Finset G) (c : G → ι) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (i : ℕ) :
    cellQuotients S c i ⊆ wordBall S (2 * i + 1) := by
  intro s hs
  obtain ⟨a, ha, b, hb, _, rfl⟩ := (mem_cellQuotients S c i s).mp hs
  simpa only [show i + (i + 1) = 2 * i + 1 by omega] using
    wordBall_mul_mem S (wordBall_inv_mem S hsym ha) hb

/-- Stabilization supplies at most one short representative per occupied cell. -/
theorem representatives_of_occupied_cells_stable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset G) (c : G → ι) {i : ℕ}
    (hstable : (wordBall S i).image c = (wordBall S (i + 1)).image c) :
    ∃ T : Finset G, T ⊆ wordBall S i ∧ T.card ≤ Fintype.card ι ∧
      ∀ g ∈ wordBall S (i + 1), ∃ t ∈ T, t⁻¹ * g ∈ cellQuotients S c i := by
  classical
  let A := (wordBall S i).image c
  have hex (x : A) : ∃ t ∈ wordBall S i, c t = x.val := Finset.mem_image.mp x.property
  let rep (x : A) : G := Classical.choose (hex x)
  have hrep (x : A) : rep x ∈ wordBall S i ∧ c (rep x) = x.val := Classical.choose_spec (hex x)
  let T := Finset.univ.image rep
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    exact (hrep x).1
  · exact (Finset.card_image_le).trans (by simpa [A] using Finset.card_le_univ A)
  · intro g hg
    have hcg : c g ∈ A := by
      dsimp [A]
      rw [hstable]
      exact Finset.mem_image_of_mem c hg
    let x : A := ⟨c g, hcg⟩
    refine ⟨rep x, Finset.mem_image_of_mem rep (Finset.mem_univ x), ?_⟩
    exact (mem_cellQuotients S c i _).mpr ⟨rep x, (hrep x).1, g, hg, (hrep x).2, rfl⟩

/-- The finite-cell part of the box principle, with actual short symmetric generators.
Every generator or its inverse is a quotient of two nearby-radius points in one cell. -/
theorem exists_short_finiteIndex_subgroup_of_cells {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset G) (c : G → ι) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ i ≤ Fintype.card ι, ∃ U : Finset G,
      U = cellQuotients S c i ∪ (cellQuotients S c i)⁻¹ ∧
      (∀ s ∈ U, s⁻¹ ∈ U) ∧ U ⊆ wordBall S (2 * i + 1) ∧
      (Subgroup.closure (U : Set G)).FiniteIndex ∧
      (Subgroup.closure (U : Set G)).index ≤ Fintype.card ι := by
  classical
  obtain ⟨i, hi, hstable⟩ := exists_occupied_cells_stable S c
  obtain ⟨T, hT, hcard, hcover⟩ := representatives_of_occupied_cells_stable S c hstable
  let Q := cellQuotients S c i
  let U := Q ∪ Q⁻¹
  have hU : ∀ s ∈ U, s⁻¹ ∈ U := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact Finset.mem_union_right _ (Finset.inv_mem_inv hs)
    · exact Finset.mem_union_left _ (by simpa using Finset.inv_mem_inv hs)
  have hb : U ⊆ wordBall S (2 * i + 1) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact cellQuotients_subset_wordBall S c hsym i hs
    · have hs' : s⁻¹ ∈ Q := by simpa using Finset.inv_mem_inv hs
      simpa using wordBall_inv_mem S hsym (cellQuotients_subset_wordBall S c hsym i hs')
  have hall := group_cover_of_ball_cover S T hsym hgen (Subgroup.closure (U : Set G)) hT
    (fun g hg => by
      obtain ⟨t, ht, htg⟩ := hcover g hg
      exact ⟨t, ht, Subgroup.subset_closure (Finset.mem_union_left _ htg)⟩)
  obtain ⟨hfinite, hindex⟩ := finiteIndex_of_finite_cover T _ hall
  exact ⟨i, hi, U, rfl, hU, hb, hfinite, hindex.trans hcard⟩

end Vtlean.Finitary
