import Vtlean.Finitary.FinitelyPresentedKernel
import Vtlean.Finitary.PolycyclicFiniteGeneration
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Finite presentations of group extensions

Use the free product of the normal subgroup with a finite-rank free group.
Finitely many conjugation relations make the image of the normal subgroup
normal; lifted quotient relators then give the required presentation.
-/

namespace Vtlean.Finitary

open scoped Pointwise

variable {G H : Type*} [Group G] [Group H]

/-- The generators in a finite presentation generate the group. -/
theorem group_fg_of_finitelyPresented [Group.IsFinitelyPresented G] : Group.FG G := by
  obtain ⟨n, f, hf, _⟩ := Group.IsFinitelyPresented.out (G := G)
  exact Group.fg_of_surjective hf

/-- Intertwining conjugation with an automorphism puts an element in the
normalizer of the image. -/
theorem mem_normalizer_range_of_conjugation (j : G →* H) (e : G ≃* G) (x : H)
    (h : ∀ g, x * j g * x⁻¹ = j (e g)) : x ∈ Subgroup.normalizer j.range := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_range]
  have he : (MulAut.conj x).toMonoidHom.comp j = j.comp e.toMonoidHom := by
    ext g
    exact h g
  change ((MulAut.conj x).toMonoidHom.comp j).range = j.range
  rw [he, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.surjective,
    ← MonoidHom.range_eq_map]

/-- An extension of finitely presented groups is finitely presented. -/
theorem finitelyPresented_extension (N : Subgroup G) [N.Normal]
    [Group.IsFinitelyPresented N] [Group.IsFinitelyPresented (G ⧸ N)] :
    Group.IsFinitelyPresented G := by
  classical
  have : Group.FG N := group_fg_of_finitelyPresented
  have : Group.FG (G ⧸ N) := group_fg_of_finitelyPresented
  have : Group.FG G := group_fg_extension N
  obtain ⟨α, hα, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  have := hα
  let q : FreeGroup α →* G ⧸ N := (QuotientGroup.mk' N).comp f
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective N).comp hf
  obtain ⟨R, hR, hrel⟩ := finitelyNormallyGenerated_ker_of_finitelyPresented q hq
  obtain ⟨S, hS, hSfinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG N)
  have : Finite R := hR
  have : Finite S := hSfinite
  let nr : R → N := fun w => ⟨f w, (QuotientGroup.eq_one_iff _).mp
    (show (w : FreeGroup α) ∈ q.ker from hrel ▸ Subgroup.subset_normalClosure w.property)⟩
  let P := Monoid.Coprod N (FreeGroup α)
  let a : N →* P := Monoid.Coprod.inl
  let b : FreeGroup α →* P := Monoid.Coprod.inr
  let F : P →* G := Monoid.Coprod.lift N.subtype f
  have hFa (n : N) : F (a n) = n := rfl
  have hFb (w : FreeGroup α) : F (b w) = f w := rfl
  let rel₁ : R → P := fun w => b w / a (nr w)
  let rel₂ : α × S → P := fun z =>
    b (FreeGroup.of z.1) * a z.2 * (b (FreeGroup.of z.1))⁻¹ /
      a (MulAut.conjNormal (f (FreeGroup.of z.1)) z.2)
  let T : Set P := Set.range rel₁ ∪ Set.range rel₂
  let K : Subgroup P := Subgroup.normalClosure T
  have hK : K ≤ F.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x (⟨w, rfl⟩ | ⟨⟨i, n⟩, rfl⟩)
    · change F (b w / a (nr w)) = 1
      rw [map_div, hFa, hFb]
      exact div_self' _
    · change F (b (FreeGroup.of i) * a n * (b (FreeGroup.of i))⁻¹ /
        a (MulAut.conjNormal (f (FreeGroup.of i)) n)) = 1
      rw [map_div, map_mul, map_mul, map_inv, hFa, hFa, hFb]
      exact div_self' _
  let p : P →* P ⧸ K := QuotientGroup.mk' K
  let j : N →* P ⧸ K := p.comp a
  let u : FreeGroup α →* P ⧸ K := p.comp b
  let Fbar : P ⧸ K →* G := QuotientGroup.lift K F hK
  have hj (n : N) : Fbar (j n) = n := by
    exact hFa n
  have hu (w : FreeGroup α) : Fbar (u w) = f w := by
    exact hFb w
  have hconj (i : α) :
      (MulAut.conj (u (FreeGroup.of i))).toMonoidHom.comp j =
        j.comp (MulAut.conjNormal (f (FreeGroup.of i))).toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense hS
    intro n hn
    change u (FreeGroup.of i) * j n * (u (FreeGroup.of i))⁻¹ =
      j (MulAut.conjNormal (f (FreeGroup.of i)) n)
    change p (b (FreeGroup.of i)) * p (a n) * (p (b (FreeGroup.of i)))⁻¹ =
      p (a (MulAut.conjNormal (f (FreeGroup.of i)) n))
    rw [← map_inv, ← map_mul, ← map_mul]
    exact QuotientGroup.eq_iff_div_mem.mpr
      (Subgroup.subset_normalClosure (Or.inr ⟨(i, ⟨n, hn⟩), rfl⟩))
  have hunormalizer : u.range ≤ Subgroup.normalizer j.range := by
    have htop : (Subgroup.normalizer j.range).comap u = ⊤ := by
      apply top_unique
      rw [← FreeGroup.closure_range_of α]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      exact mem_normalizer_range_of_conjugation j
        (MulAut.conjNormal (f (FreeGroup.of i))) (u (FreeGroup.of i))
        (fun n => DFunLike.congr_fun (hconj i) n)
    rintro x ⟨w, rfl⟩
    exact show w ∈ (Subgroup.normalizer j.range).comap u from htop ▸ Subgroup.mem_top w
  have hsup : j.range ⊔ u.range = ⊤ := by
    rw [← Monoid.Coprod.range_eq p]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K)
  have : j.range.Normal := Subgroup.normalizer_eq_top_iff.mp (top_unique (by
    rw [← hsup]
    exact sup_le j.range.le_normalizer hunormalizer))
  have hqker : q.ker ≤ j.range.comap u := by
    rw [← hrel]
    apply Subgroup.normalClosure_le_normal
    intro w hw
    have he : u w = j (nr ⟨w, hw⟩) := QuotientGroup.eq_iff_div_mem.mpr
      (Subgroup.subset_normalClosure (Or.inl ⟨⟨w, hw⟩, rfl⟩))
    exact ⟨nr ⟨w, hw⟩, he.symm⟩
  have hFbar_inj : Function.Injective Fbar := by
    apply (MonoidHom.ker_eq_bot_iff Fbar).mp
    apply bot_unique
    intro x hx
    have hxprod : x ∈ (j.range : Set (P ⧸ K)) * (u.range : Set (P ⧸ K)) := by
      rw [← Subgroup.normal_mul, hsup]
      trivial
    obtain ⟨v, ⟨n, rfl⟩, w, ⟨z, rfl⟩, rfl⟩ := hxprod
    have hz : q z = 1 := by
      have he := congrArg (QuotientGroup.mk' N) (show Fbar (j n * u z) = 1 from hx)
      change (QuotientGroup.mk' N) (f z) = 1
      simpa only [map_mul, hj, hu, map_one, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff (n : G)).mpr n.property, one_mul] using he
    have hmem : j n * u z ∈ j.range := j.range.mul_mem ⟨n, rfl⟩ (hqker hz)
    obtain ⟨m, hm⟩ := hmem
    have hmone : m = 1 := by
      apply Subtype.ext
      change (m : G) = 1
      rw [← hj m, hm]
      exact hx
    change j n * u z = 1
    rw [← hm, hmone, map_one]
  have hFbar_surj : Function.Surjective Fbar := by
    intro g
    obtain ⟨w, rfl⟩ := hf g
    exact ⟨u w, hu w⟩
  have : Group.IsFinitelyPresented (P ⧸ K) := Group.IsFinitelyPresented.quotient K
    ⟨T, (Set.finite_range rel₁).union (Set.finite_range rel₂), rfl⟩
  exact Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective Fbar ⟨hFbar_inj, hFbar_surj⟩)

end Vtlean.Finitary
