import Vtlean.NonVN.Series

/-!
# Refining the derived layers into cyclic factors

The construction uses each supplied finite generating set in the same
ambient ball. No marked solvability or polycyclicity hypothesis is used.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {A K U V : Subgroup G} {t : G} {B : Finset G}

open Subgroup

theorem normal_between (h : A ≤ K) (hu : K ≤ U) (hv : ⁅U,U⁆ ≤ A) :
    (A.subgroupOf K).Normal :=
  (normal_subgroupOf_iff_le_normalizer h).mpr
    (le_normalizer_iff_commutator_le_right.mpr
      ((commutator_mono hu (h.trans hu)).trans hv))

/-- Adjoining a single element to a normal subgroup gives a cyclic factor,
directly in the ambient presentation. -/
theorem cyclic_adjoin (hN : (A.subgroupOf K).Normal)
    (hA : A ≤ K) (ht : t ∈ K) (hK : K = closure ((A : Set G) ∪ {t})) :
    CyclicBy A K t := by
  refine ⟨ht,?_⟩
  intro y hy
  have conj := (normal_subgroupOf_iff hA).mp hN
  rw [hK] at hy
  induction hy using Subgroup.closure_induction_right with
  | one => exact ⟨0,by simp⟩
  | mul_right x _ z hz ih =>
    obtain ⟨n,hn⟩ := ih
    rcases hz with hz | hz
    · exact ⟨n, by rw [←mul_assoc]; exact A.mul_mem hn hz⟩
    · change z = t at hz
      subst z
      refine ⟨n+1,?_⟩
      rw [zpow_add_one, mul_inv_rev]
      simpa only [inv_inv, mul_assoc] using conj _ _ hn (K.inv_mem ht)
  | mul_inv_cancel x _ z hz ih =>
    obtain ⟨n,hn⟩ := ih
    rcases hz with hz | hz
    · exact ⟨n, by rw [←mul_assoc]; exact A.mul_mem hn (A.inv_mem hz)⟩
    · change z = t at hz
      subst z
      refine ⟨n-1,?_⟩
      rw [zpow_sub_one, mul_inv_rev, inv_inv]
      simpa only [mul_assoc] using conj _ _ hn ht

/-- Refine any finitely marked abelian section by adjoining its short
generators one at a time. The lower subgroup need not be finitely marked. -/
theorem refine_abelian (hv : V ≤ U) (hcomm : ⁅U,U⁆ ≤ V)
    (T : Finset G) (hT : closure (T : Set G) = U) (hB : T ⊆ B) :
    Spans B V U := by
  classical
  suffices aux : ∀ F : Finset G, F ⊆ T → Spans B V (V ⊔ closure (F : Set G)) by
    simpa only [hT, sup_eq_right.mpr hv] using aux T (Finset.Subset.refl T)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    simpa using Spans.refl B V
  | @insert t F _ ih =>
    intro hsub
    let J := V ⊔ closure (F : Set G)
    let L := V ⊔ closure (↑(insert t F : Finset G) : Set G)
    have h1 : J ≤ L := sup_le_sup_left (closure_mono
      (Finset.coe_subset.mpr (Finset.subset_insert t F))) V
    have h2 : L ≤ U := sup_le hv ((closure_mono (Finset.coe_subset.mpr hsub)).trans hT.le)
    have h3 : ⁅U,U⁆ ≤ J := hcomm.trans le_sup_left
    have hN := normal_between h1 h2 h3
    have ht : t ∈ L := (show closure (↑(insert t F : Finset G) : Set G) ≤ L from le_sup_right)
      (subset_closure (Finset.mem_insert_self _ _))
    have hL : L = closure ((J : Set G) ∪ {t}) := by
      rw [Subgroup.closure_union,Subgroup.closure_eq]
      unfold L J
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union]
      ac_rfl
    refine (ih ((Finset.subset_insert t F).trans hsub)).snoc ⟨h1,hN,.inr ?_⟩
    exact ⟨t,hB (hsub (Finset.mem_insert_self _ _)),cyclic_adjoin hN h1 ht hL⟩

/-- Derived terms as ambient subgroups, avoiding successive subtype changes. -/
def derived (N : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | n+1 => ⁅derived N n, derived N n⁆

theorem derived_eq_map (N : Subgroup G) (s : ℕ) :
    derived N s = (derivedSeries N s).map N.subtype := by
  induction s with
  | zero =>
    rw [derived,derivedSeries_zero]
    ext x
    exact ⟨fun hx => ⟨⟨x,hx⟩,trivial,rfl⟩,fun ⟨y,_,hy⟩ => hy ▸ y.property⟩
  | succ n ih =>
    rw [derived,derivedSeries_succ,Subgroup.map_commutator,ih]

theorem derived_refinement (N : Subgroup G) (s : ℕ)
    (gens : ∀ a < s, ∃ T : Finset G, closure (T : Set G) = derived N a ∧ T ⊆ B) :
    Spans B (derived N s) N := by
  induction s with
  | zero => exact Spans.refl _ _
  | succ n ih =>
    obtain ⟨T,ht,hb⟩ := gens n (Nat.lt_succ_self n)
    exact (refine_abelian (derived N n).commutator_le_self le_rfl T ht hb).trans
      (ih fun a ha => gens a (Nat.lt_succ_of_lt ha))

end Vtlean.NonVN
