/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceMix

/-! A separated cloud with a small local bound has a tail of large mass. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {A : Type} [Fintype A] {U V : A → Table I} {j k l m : ℕ}

/-- Entries use probability normalization. Multiply squared distances by the sample count. -/
def LocalBound (U : A → Table I) (r : ℝ) (m : ℕ) : Prop :=
  ∀ s : Finset A, (∀ x ∈ s, ∀ y ∈ s, Fintype.card A * pair (U x - U y) (U x - U y)
    ≤ r * Fintype.card I) → s.card ≤ m

theorem code_count (s : Finset A) (q : Fin l → A → ℝ)
    (h : ∀ u : Finset A, u ⊆ s →
      (∀ x ∈ u, ∀ y ∈ u, tag k j q x = tag k j q y) → u.card ≤ m) :
    s.card ≤ m * radix k j ^ l := by
  classical
  have n : Fintype.card (Fin l → Fin (radix k j)) = radix k j ^ l := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [← n, ← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := tag k j q) (fun _ _ => mem_univ _)
  intro z _
  exact h _ (filter_subset _ _) (fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem few [Nonempty I] (h : Factors U V l) (hl : l ≤ k) (hc : 0 < c)
    (localCap : LocalBound U (27*c) m) (mass : trace (rowGram U) ≤ Fintype.card I)
    (jk : 0 < j) (scale : (k:ℝ) ≤ (j:ℝ)^2*c)
    (low : trace (rowGram V) ≤ c * Fintype.card I) :
    Fintype.card A ≤ 2 * (m * radix k j ^ k) := by
  obtain ⟨s,hs,good⟩ := mark h hl (show 0 < c * Fintype.card I by positivity) low
  refine hs.trans (Nat.mul_le_mul_left 2 ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left m
    (Nat.pow_le_pow_right (show 0 < radix k j by unfold radix; omega) hl))
  apply code_count s h.q
  intro u sub same
  apply localCap u
  intro x hx y hy
  obtain ⟨xv,xq⟩ := good x (sub hx)
  obtain ⟨yv,yq⟩ := good y (sub hy)
  exact h.in_one_cell hc.le mass xv yv (tag_diff jk scale hl xq yq (same x hx y hy))

theorem rich [Nonempty I] (U : A → Table I) (hc : 0 < c) (ha : 0 ≤ a)
    (localCap : LocalBound U (27*c) m) (mass : trace (rowGram U) ≤ Fintype.card I)
    (budget : (Fintype.card I:ℝ) ≤ k*a)
    (jk : 0 < j) (scale : (k:ℝ) ≤ (j:ℝ)^2*c)
    (large : 2 * (m * radix k j ^ k) < Fintype.card A) :
    ∃ V : A → Table I, Weaker V U ∧ c * Fintype.card I ≤ trace (rowGram V) ∧
      purity V ≤ a * Fintype.card I := by
  obtain ⟨l,hl,V,⟨p⟩,cut⟩ := peel U ha (mass.trans budget)
  refine ⟨V,p.weaker,?_,cut.trans (mul_le_mul_of_nonneg_left (p.trace_le.trans mass) ha)⟩
  exact le_of_not_gt fun low => (not_le_of_gt large)
    (few p hl hc localCap mass jk scale low.le)

end Growth.Sieve
