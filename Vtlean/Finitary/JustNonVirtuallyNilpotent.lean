import Vtlean.Finitary.InfiniteAbelianNormalReduction
import Mathlib.Order.Zorn

/-! # Actual just-non-VN quotients of non-VN polycyclic groups -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G]

/-- Just-non-VN means non-VN with every proper quotient virtually nilpotent. -/
def IsJustNonVirtuallyNilpotent (G : Type*) [Group G] : Prop :=
  ¬ Group.IsVirtuallyNilpotent G ∧
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → Group.IsVirtuallyNilpotent (G ⧸ N)

/-- Finite generation of the actual union makes a nonempty directed family
of subgroups attain its supremum. No finite presentation is needed. -/
theorem directed_subgroup_family_stabilizes_of_fg_sup {ι : Type*} [Nonempty ι]
    (K : ι → Subgroup G) (hK : Directed (· ≤ ·) K) (hfg : (iSup K).FG) :
    ∃ i, K i = iSup K := by
  classical
  obtain ⟨S, hS⟩ := hfg
  have hdir : Directed (· ⊆ ·) (fun i => (K i : Set G)) := hK
  have hcontained : (S : Set G) ⊆ ⋃ i, (K i : Set G) := by
    rw [← Subgroup.coe_iSup_of_directed hK, ← hS]
    exact Subgroup.subset_closure
  obtain ⟨i, hi⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hcontained
  refine ⟨i, le_antisymm (le_iSup K i) ?_⟩
  rw [← hS]
  exact (Subgroup.closure_le _).mpr hi

/-- Maximize the actual normal kernel with non-VN quotient. Polycyclic
subgroup finite generation makes every nonempty chain stabilize. -/
theorem exists_maximal_nonVirtuallyNilpotent_quotient
    (hpoly : IsPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (M : Subgroup G) (_hM : M.Normal), ¬ Group.IsVirtuallyNilpotent (G ⧸ M) ∧
      ∀ (L : Subgroup G) [L.Normal], M < L → Group.IsVirtuallyNilpotent (G ⧸ L) := by
  classical
  let s : Set (Subgroup G) := {N | ∃ (_ : N.Normal), ¬ Group.IsVirtuallyNilpotent (G ⧸ N)}
  have hbot : (⊥ : Subgroup G) ∈ s := by
    refine ⟨inferInstance, ?_⟩
    intro h
    exact hG (isVirtuallyNilpotent_of_surjective QuotientGroup.quotientBot.toMonoidHom
      QuotientGroup.quotientBot.surjective h)
  have hchain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hc hlinear y hy
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have hfg : (⨆ i : c, (i : Subgroup G)).FG :=
      hpoly.virtuallyPolycyclic.subgroup_fg _
    obtain ⟨i, hi⟩ := directed_subgroup_family_stabilizes_of_fg_sup
      (fun i : c => (i : Subgroup G)) hlinear.directedOn.directed_val hfg
    refine ⟨i, hc i.property, ?_⟩
    intro z hz
    rw [hi]
    exact le_iSup_of_le (⟨z, hz⟩ : c) le_rfl
  obtain ⟨M, _, hmax⟩ := zorn_le_nonempty₀ s hchain ⊥ hbot
  obtain ⟨hn, hnot⟩ := hmax.1
  refine ⟨M, hn, hnot, ?_⟩
  intro L hL hlt
  by_contra hbad
  exact hlt.not_ge (hmax.2 ⟨hL, hbad⟩ hlt.le)

/-- Every non-VN polycyclic group has an actual polycyclic just-non-VN quotient. -/
theorem exists_polycyclic_justNonVirtuallyNilpotent_quotient
    (hpoly : IsPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (M : Subgroup G) (_hM : M.Normal),
      IsPolycyclic (G ⧸ M) ∧ IsJustNonVirtuallyNilpotent (G ⧸ M) := by
  obtain ⟨M, hM, hnot, hmax⟩ := exists_maximal_nonVirtuallyNilpotent_quotient hpoly hG
  have := hM
  refine ⟨M, hM, IsPolycyclic.of_surjective (QuotientGroup.mk' M)
    (QuotientGroup.mk'_surjective M) hpoly, hnot, ?_⟩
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
  exact isVirtuallyNilpotent_of_surjective
    (QuotientGroup.quotientKerEquivOfSurjective f hf).toMonoidHom
    (QuotientGroup.quotientKerEquivOfSurjective f hf).surjective
    (hmax f.ker (lt_of_le_of_ne hle hne))

/-- A just-non-VN group has no nontrivial finite normal subgroup. -/
theorem IsJustNonVirtuallyNilpotent.finite_normal_eq_bot
    (h : IsJustNonVirtuallyNilpotent G) (N : Subgroup G) [N.Normal] [Finite N] : N = ⊥ := by
  by_contra hne
  exact h.1 ((isVirtuallyNilpotent_quotient_finite_iff N).mp (h.2 N hne))

/-- In a just-non-VN group the conjugation image on every nontrivial normal
subgroup is infinite, because its actual quotient is VN. -/
theorem IsJustNonVirtuallyNilpotent.infinite_conjugation_image
    (h : IsJustNonVirtuallyNilpotent G) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    Infinite (MulAut.conjNormal : G →* MulAut N).range :=
  infinite_conjugation_image_of_nonVN N h.1 (h.2 N hN)

/-- The polycyclic just-non-VN case has an actual infinite finitely generated
abelian normal subgroup, with infinite actual conjugation image and VN quotient. -/
theorem IsJustNonVirtuallyNilpotent.exists_infinite_abelian_normal
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G) :
    ∃ (A : Subgroup G) (_hA : A.Normal), Infinite A ∧ IsMulCommutative A ∧ Group.FG A ∧
      Group.IsVirtuallyNilpotent (G ⧸ A) ∧
      Infinite (MulAut.conjNormal : G →* MulAut A).range := by
  obtain ⟨H, hH, f, hf, hker, _, _, A, hAnormal, hAinf, hAcomm, _⟩ :=
    exists_polycyclic_infinite_abelian_reduction hpoly h.1
  let _ := hH
  have := hker
  have := hAnormal
  have := hAinf
  have := hAcomm
  have hinj : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (h.finite_normal_eq_bot f.ker)
  let B := A.comap f
  have hBinf : Infinite B := Infinite.of_surjective (f.subgroupComap A)
    (f.subgroupComap_surjective_of_surjective A hf)
  have hBcomm : IsMulCommutative B := A.comap_injective_isMulCommutative hinj
  have hBne : B ≠ ⊥ := by
    intro heq
    have : Finite B := by rw [heq]; infer_instance
    exact not_finite B
  have hBnormal : B.Normal := inferInstance
  exact ⟨B, hBnormal, hBinf, hBcomm,
    (IsPolycyclic.of_injective B.subtype Subtype.val_injective hpoly).fg,
    h.2 B hBne, h.infinite_conjugation_image B hBne⟩

/-- Assemble the actual just-non-VN quotient and its infinite finitely
generated abelian normal subgroup with VN quotient and infinite conjugation. -/
theorem exists_polycyclic_nonVN_abelian_action_reduction
    (hpoly : IsPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (M : Subgroup G) (_hM : M.Normal), IsPolycyclic (G ⧸ M) ∧
      IsJustNonVirtuallyNilpotent (G ⧸ M) ∧
      ∃ (A : Subgroup (G ⧸ M)) (_hA : A.Normal), Infinite A ∧ IsMulCommutative A ∧ Group.FG A ∧
        Group.IsVirtuallyNilpotent ((G ⧸ M) ⧸ A) ∧
        Infinite (MulAut.conjNormal : (G ⧸ M) →* MulAut A).range := by
  obtain ⟨M, hM, hpolyQ, hQ⟩ := exists_polycyclic_justNonVirtuallyNilpotent_quotient hpoly hG
  exact ⟨M, hM, hpolyQ, hQ, hQ.exists_infinite_abelian_normal hpolyQ⟩

/-- The full VP-but-non-VN input supplies an actual normal finite-index
polycyclic core and a just-non-VN quotient with the abelian action data. -/
theorem exists_virtuallyPolycyclic_nonVN_abelian_action_reduction
    (hpoly : IsVirtuallyPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (P : Subgroup G) (_hP : P.Normal), P.FiniteIndex ∧ IsPolycyclic P ∧
      ∃ (M : Subgroup P) (_hM : M.Normal), IsPolycyclic (P ⧸ M) ∧
        IsJustNonVirtuallyNilpotent (P ⧸ M) ∧
        ∃ (A : Subgroup (P ⧸ M)) (_hA : A.Normal),
          Infinite A ∧ IsMulCommutative A ∧ Group.FG A ∧
          Group.IsVirtuallyNilpotent ((P ⧸ M) ⧸ A) ∧
          Infinite (MulAut.conjNormal : (P ⧸ M) →* MulAut A).range := by
  obtain ⟨P, hPnormal, hPindex, hPpoly, hPnon⟩ := hpoly.exists_nonVN_normal_core hG
  exact ⟨P, hPnormal, hPindex, hPpoly,
    exists_polycyclic_nonVN_abelian_action_reduction hPpoly hPnon⟩

end Vtlean.Finitary
