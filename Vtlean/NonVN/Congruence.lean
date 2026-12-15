import Vtlean.NonVN.PowerCore

/-!
# Congruence classes in a torsion-free abelian quotient

A finite cyclic factor costs nothing. Injectivity of the power map
cancels its finite index. Each infinite factor costs at most 13.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Extension

open Subgroup
variable {J K N : Subgroup G} {t : G} {S U : Finset G}
variable {r M D : ℕ} {X d R : ℝ}

variable {Q : Type v} [CommGroup Q] {A B : Subgroup Q}

theorem finite_image (f : G →* Q) (h : N.relIndex J ≠ 0) :
    (N.map f).relIndex (J.map f) ≠ 0 := by
  obtain ⟨F,hF⟩ := representatives h
  apply Covered.finite (B:=markImage f F)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  obtain ⟨a,ha,hj,hh⟩ := hF y hy
  exact ⟨f a,(mem_markImage _ _).mpr ⟨a,ha,rfl⟩,mem_map_of_mem f hj,
    by rw [←map_inv,←map_mul]; exact mem_map_of_mem f hh⟩

theorem cyclic_image (f : G →* Q) (h : CyclicBy J K t) :
    CyclicBy (J.map f) (K.map f) (f t) := by
  refine ⟨mem_map_of_mem f h.1,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  obtain ⟨n,hn⟩ := h.2 y hy
  exact ⟨n,by rw [←map_zpow,←map_inv,←map_mul]; exact mem_map_of_mem f hn⟩

def powers (B : Subgroup Q) := B.map (powMonoidHom 13)

theorem powers_le (B : Subgroup Q) : powers B ≤ B := by
  rintro _ ⟨x,hx,rfl⟩
  exact B.pow_mem hx _

theorem powers_mono (h : A ≤ B) : powers A ≤ powers B := map_mono h

theorem cyclic_mod {u : Q} (h : CyclicBy A B u) :
    (A ⊔ powers B).relIndex B ≠ 0 ∧ (A ⊔ powers B).relIndex B ≤ 13 := by
  let L := (A ⊔ powers B).subgroupOf B
  let f : Fin 13 → B ⧸ L :=
    fun i => QuotientGroup.mk (⟨u^i.val,B.pow_mem h.1 i.val⟩:B)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n,hn⟩ := h.2 x x.property
    obtain ⟨i,q,hi,rfl⟩ := split_exp n (by norm_num : 0 < (13:ℕ))
    rw [zpow_add,zpow_natCast,zpow_mul,zpow_natCast,mul_inv_rev,mul_assoc] at hn
    have hp : (u^13)^q ∈ powers B := by
      have hu : u^13 ∈ powers B := mem_map_of_mem (powMonoidHom 13) h.1
      exact (powers B).zpow_mem hu q
    have he := (A ⊔ powers B).mul_mem
      ((le_sup_right : powers B ≤ A ⊔ powers B) hp)
      ((le_sup_left : A ≤ A ⊔ powers B) hn)
    rw [mul_inv_cancel_left] at he
    exact ⟨⟨i,hi⟩,QuotientGroup.eq.mpr he⟩
  have : Finite (B ⧸ L) := Finite.of_surjective f hf
  exact ⟨finiteIndex_iff.mp (finiteIndex_iff_finite_quotient.mpr this),
    (Nat.card_le_card_of_surjective f hf).trans (Nat.card_fin _).le⟩

theorem finite_congruence (hi : Function.Injective (powMonoidHom 13 : Q →* Q))
    (hle : A ≤ B) (hf : A.relIndex B ≠ 0) :
    (powers B).relIndex B = (powers A).relIndex A := by
  have he := relIndex_mul_relIndex (powers A) (powers B) B (powers_mono hle) (powers_le B)
  have hm := relIndex_map_map_of_injective A B (f:=(powMonoidHom 13 : Q →* Q)) hi
  rw [←relIndex_mul_relIndex _ A _ (powers_le A) hle] at he
  unfold powers at he ⊢
  rw [hm,mul_comm (A.relIndex B)] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hf) he

theorem congruence_count (hi : Function.Injective (powMonoidHom 13 : Q →* Q))
    (h : CyclicSeries J r) (f : G →* Q) :
    (powers (J.map f)).relIndex (J.map f) ≠ 0 ∧ (powers (J.map f)).relIndex (J.map f) ≤ 13^r := by
  induction h with
  | bot =>
    simp [powers]
  | @snoc J K q t _ hj _ hs ih =>
    have hle := map_mono (f:=f) hj
    by_cases hf : J.relIndex K = 0
    · simp only [cost,hf,↓reduceIte,pow_succ]
      have hp := powers_mono hle
      have hn := cyclic_mod (cyclic_image f hs)
      rw [←relIndex_mul_relIndex _ (J.map f ⊔ powers (K.map f)) _ le_sup_right
        (sup_le hle (powers_le _)),relIndex_sup_right]
      refine ⟨mul_ne_zero (fun hh => ih.1 (relIndex_eq_zero_of_le_left hp hh)) hn.1,?_⟩
      exact Nat.mul_le_mul ((relIndex_le_of_le_left hp ih.1).trans ih.2) hn.2
    · rw [finite_congruence hi hle (finite_image f hf)]
      simpa [cost,hf] using ih

theorem collision (hi : Function.Injective (powMonoidHom 13 : Q →* Q))
    (h : CyclicSeries N r)
    (f : N →* Q) (hs : Function.Surjective f)
    (x : ℕ → Q) :
    ∃ i j : ℕ, i < j ∧ j ≤ 13^r ∧ ∃ y : Q, (x i)⁻¹*x j = y^13 := by
  have hh := subgroup_of_series h le_rfl
  rw [subgroupOf_self] at hh
  have hm := congruence_count hi hh f
  rw [map_top_of_surjective f hs,relIndex_top_right] at hm
  let A := powers (⊤ : Subgroup Q)
  have hfin : Finite (Q ⧸ A) := finiteIndex_iff_finite_quotient.mp (finiteIndex_iff.mpr hm.1)
  let := Fintype.ofFinite (Q ⧸ A)
  let g := fun i : Fin (13^r+1) => (QuotientGroup.mk (x i.val) : Q ⧸ A)
  have hb : Fintype.card (Q ⧸ A) ≤ 13^r := by
    rw [←Nat.card_eq_fintype_card]
    exact hm.2
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp only [Fintype.card_fin]; omega)
  have hu (i j : Fin (13^r+1)) (hij : i < j) (he : g i = g j) :
      ∃ a b : ℕ, a < b ∧ b ≤ 13^r ∧ ∃ y : Q, (x a)⁻¹*x b = y^13 := by
    have ht : (x i.val)⁻¹*x j.val ∈ A := QuotientGroup.eq.mp he
    obtain ⟨y,_,hy⟩ := mem_map.mp ht
    exact ⟨i.val,j.val,hij,Nat.le_of_lt_succ j.isLt,y,hy.symm⟩
  exact (lt_or_gt_of_ne hij).elim (fun h => hu i j h heq) (fun h => hu j i h heq.symm)

end Extension

end Vtlean.NonVN
