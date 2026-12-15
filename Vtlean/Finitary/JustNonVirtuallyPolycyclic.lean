import Vtlean.Finitary.PolycyclicFinitePresentation
import Vtlean.Finitary.VirtuallyPolycyclicExtension
import Mathlib.Order.Zorn

/-! # Just-non-virtually-polycyclic quotients

Finite presentation of VP groups makes the family of normal subgroups with
non-VP quotient closed under nonempty chains. Zorn's lemma then gives an
actual JNVP quotient of every finitely generated non-VP group.
-/

namespace Vtlean.Finitary

variable {G : Type*} [Group G]

/-- A group is just-non-VP if it is non-VP and all its proper quotient groups
are VP. Properness is expressed by nontriviality of the normal kernel. -/
def IsJustNonVirtuallyPolycyclic (G : Type*) [Group G] : Prop :=
  ¬ IsVirtuallyPolycyclic G ∧
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → IsVirtuallyPolycyclic (G ⧸ N)

/-- Maximize the normal kernel among quotients that are not virtually
polycyclic. The chain argument uses the proved finite presentation of VP. -/
theorem exists_maximal_nonVirtuallyPolycyclic_quotient [Group.FG G]
    (hG : ¬ IsVirtuallyPolycyclic G) :
    ∃ (M : Subgroup G) (_hM : M.Normal),
      ¬ IsVirtuallyPolycyclic (G ⧸ M) ∧
        ∀ (L : Subgroup G) [L.Normal], M < L → IsVirtuallyPolycyclic (G ⧸ L) := by
  classical
  let s : Set (Subgroup G) := {N | ∃ (_ : N.Normal), ¬ IsVirtuallyPolycyclic (G ⧸ N)}
  have hbot : (⊥ : Subgroup G) ∈ s := by
    refine ⟨inferInstance, ?_⟩
    intro h
    exact hG (IsVirtuallyPolycyclic.of_surjective QuotientGroup.quotientBot.toMonoidHom
      QuotientGroup.quotientBot.surjective h)
  have hchain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hc hlinear y hy
    have hnormal (N : Subgroup G) (hN : N ∈ c) : N.Normal := (hc hN).choose
    have : (sSup c).Normal := Subgroup.sSup_normal c hnormal
    refine ⟨sSup c, ⟨inferInstance, ?_⟩, fun z hz => le_sSup hz⟩
    intro hVP
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have : ∀ i : c, (i : Subgroup G).Normal := fun i => hnormal i i.property
    have : Group.IsFinitelyPresented (G ⧸ sSup c) := hVP.finitelyPresented
    have : Group.IsFinitelyPresented (G ⧸ ⨆ i : c, (i : Subgroup G)) := by
      exact Group.IsFinitelyPresented.equiv (QuotientGroup.quotientMulEquivOfEq
        (show sSup c = ⨆ i : c, (i : Subgroup G) from sSup_eq_iSup' c))
    obtain ⟨i, hi⟩ := directed_normal_family_stabilizes_of_finitelyPresented
      (fun i : c => (i : Subgroup G)) hlinear.directedOn.directed_val
    have hieq : (i : Subgroup G) = sSup c := by
      simpa only [sSup_eq_iSup'] using hi
    obtain ⟨hn, hnot⟩ := hc i.property
    apply hnot
    exact IsVirtuallyPolycyclic.of_injective
      (QuotientGroup.quotientMulEquivOfEq hieq).toMonoidHom
      (QuotientGroup.quotientMulEquivOfEq hieq).injective hVP
  obtain ⟨M, _, hmax⟩ := zorn_le_nonempty₀ s hchain ⊥ hbot
  obtain ⟨hn, hnot⟩ := hmax.1
  refine ⟨M, hn, hnot, ?_⟩
  intro L hL hlt
  by_contra hbad
  exact hlt.not_ge (hmax.2 ⟨hL, hbad⟩ hlt.le)

/-- Every finitely generated non-VP group has an actual JNVP quotient. -/
theorem exists_justNonVirtuallyPolycyclic_quotient [Group.FG G]
    (hG : ¬ IsVirtuallyPolycyclic G) :
    ∃ (M : Subgroup G) (_hM : M.Normal), IsJustNonVirtuallyPolycyclic (G ⧸ M) := by
  obtain ⟨M, hM, hnot, hmax⟩ := exists_maximal_nonVirtuallyPolycyclic_quotient hG
  have := hM
  refine ⟨M, hM, hnot, ?_⟩
  intro N hN hNne
  let f : G →* (G ⧸ M) ⧸ N := (QuotientGroup.mk' N).comp (QuotientGroup.mk' M)
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective N).comp (QuotientGroup.mk'_surjective M)
  have hle : M ≤ f.ker := by
    intro g hg
    change (QuotientGroup.mk' N) ((QuotientGroup.mk' M) g) = 1
    have hg' : (QuotientGroup.mk' M) g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [hg', map_one]
  have hne : M ≠ f.ker := by
    intro heq
    apply hNne
    apply bot_unique
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x
    have hg : g ∈ f.ker := (QuotientGroup.eq_one_iff _).mpr hx
    have hgM : g ∈ M := heq.symm ▸ hg
    exact (QuotientGroup.eq_one_iff g).mpr hgM
  have hVP := hmax f.ker (lt_of_le_of_ne hle hne)
  exact IsVirtuallyPolycyclic.of_surjective
    (QuotientGroup.quotientKerEquivOfSurjective f hf).toMonoidHom
    (QuotientGroup.quotientKerEquivOfSurjective f hf).surjective hVP

/-- The JNVP quotient can be supplied as a surjective homomorphism, so the
existing word-ball quotient transport applies directly. -/
theorem exists_justNonVirtuallyPolycyclic_surjection [Group.FG G]
    (hG : ¬ IsVirtuallyPolycyclic G) :
    ∃ (M : Subgroup G) (_hM : M.Normal) (f : G →* G ⧸ M),
      Function.Surjective f ∧ IsJustNonVirtuallyPolycyclic (G ⧸ M) := by
  obtain ⟨M, hM, h⟩ := exists_justNonVirtuallyPolycyclic_quotient hG
  exact ⟨M, hM, QuotientGroup.mk' M, QuotientGroup.mk'_surjective M, h⟩

/-- In the manuscript's local reduction, the kernel below a nontrivial
normal subgroup remains non-VP if its quotient is polycyclic. -/
theorem IsJustNonVirtuallyPolycyclic.nonVP_kernel
    (hG : IsJustNonVirtuallyPolycyclic G) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) (K : Subgroup N) [K.Normal] (hpoly : IsPolycyclic (N ⧸ K)) :
    ¬ IsVirtuallyPolycyclic K := by
  intro hK
  have hNVP := isVirtuallyPolycyclic_extension K hK hpoly.virtuallyPolycyclic
  exact hG.1 (isVirtuallyPolycyclic_extension N hNVP (hG.2 N hN))

/-- Ambient-subgroup form of the preceding theorem, matching the actual
normal subgroups returned by the local growth reduction. -/
theorem IsJustNonVirtuallyPolycyclic.nonVP_subgroup
    (hG : IsJustNonVirtuallyPolycyclic G) (N K : Subgroup G) [N.Normal] [K.Normal]
    (hN : N ≠ ⊥) (hKN : K ≤ N) (hpoly : IsPolycyclic (N ⧸ K.subgroupOf N)) :
    ¬ IsVirtuallyPolycyclic K := by
  intro hK
  apply hG.nonVP_kernel N hN (K.subgroupOf N) hpoly
  exact IsVirtuallyPolycyclic.of_injective
    (Subgroup.subgroupOfEquivOfLe hKN).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hKN).injective hK

/-- A JNVP group is infinite, so none of its finite word balls exhausts it. -/
theorem IsJustNonVirtuallyPolycyclic.infinite (hG : IsJustNonVirtuallyPolycyclic G) :
    Infinite G := by
  cases finite_or_infinite G with
  | inl h => exact False.elim (hG.1 isVirtuallyPolycyclic_of_finite)
  | inr h => exact h

end Vtlean.Finitary
