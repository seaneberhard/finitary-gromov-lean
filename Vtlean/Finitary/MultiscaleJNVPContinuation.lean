import Vtlean.Finitary.MultiscaleGrowthTransport
import Vtlean.Finitary.JustNonVirtuallyPolycyclic
import Vtlean.Finitary.PolycyclicDerivedQuotient

/-! # Actual just-non-VP continuation with all multiscale coordinates -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- No finite-radius nonexhaustion input is needed for a JNVP running group. -/
theorem IsJustNonVirtuallyPolycyclic.wordBall_nonexhaustion
    (hG : IsJustNonVirtuallyPolycyclic G) (S : Finset G) (r : ℝ) :
    ∃ g : G, g ∉ wordBall S ⌊r⌋₊ := by
  let := hG.infinite
  exact (wordBall S ⌊r⌋₊).exists_notMem

omit [DecidableEq G] in
/-- The exact mapped derived subgroup in multiscale reduction is non-VP. -/
theorem IsJustNonVirtuallyPolycyclic.nonVP_mapped_derived
    (hG : IsJustNonVirtuallyPolycyclic G) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) (ℓ : ℕ)
    (hpoly : IsPolycyclic (N ⧸ derivedSeries N ℓ))
    (hnormal : ((derivedSeries N ℓ).map N.subtype).Normal) :
    ¬ IsVirtuallyPolycyclic ((derivedSeries N ℓ).map N.subtype) := by
  let := hnormal
  have hKN : (derivedSeries N ℓ).map N.subtype ≤ N := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  apply hG.nonVP_subgroup N _ hN hKN
  let f := QuotientGroup.quotientMulEquivOfEq (mapped_derived_subgroupOf_eq G N ℓ)
  exact IsPolycyclic.of_injective f.toMonoidHom f.injective hpoly

/-- A finitely generated normal kernel with polycyclic quotient has an actual
JNVP quotient. Its image generators retain every upper ball bound, and its
infinitude supplies every future nonexhaustion witness internally. -/
theorem exists_JNVP_multiscale_continuation
    (hG : IsJustNonVirtuallyPolycyclic G) (N K : Subgroup G) [N.Normal] [K.Normal]
    (hN : N ≠ ⊥) (hKN : K ≤ N) (hpoly : IsPolycyclic (N ⧸ K.subgroupOf N))
    (T : Finset G) (hgen : Subgroup.closure (T : Set G) = K)
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) {R e : ℝ} {q : ℕ → ℝ} {n : ℕ}
    (h : MultiscaleGrowthBounds T R e q n) :
    ∃ (M : Subgroup K) (hM : M.Normal),
      let _ := hM
      let _ := Classical.decEq (K ⧸ M)
      ∃ (f : K →* K ⧸ M) (U : Finset K) (V : Finset (K ⧸ M)),
        Function.Surjective f ∧ U.image K.subtype = T ∧ V = U.image f ∧
        IsJustNonVirtuallyPolycyclic (K ⧸ M) ∧
        (∀ v ∈ V, v⁻¹ ∈ V) ∧ Subgroup.closure (V : Set (K ⧸ M)) = ⊤ ∧
        MultiscaleGrowthBounds V R e q n ∧
        (∀ r : ℕ, (wordBall V r).card ≤ (wordBall T r).card) ∧
        ∀ r : ℝ, ∃ g : K ⧸ M, g ∉ wordBall V ⌊r⌋₊ := by
  classical
  have hnonVP := hG.nonVP_subgroup N K hN hKN hpoly
  obtain ⟨U, hsymU, hgenU, himage, hballs⟩ :=
    exists_subgroup_generators_preserving_balls K T hgen hsym
  let : Group.FG K := Group.fg_iff.mpr ⟨(U : Set K), hgenU, U.finite_toSet⟩
  obtain ⟨M, hM, f, hf, hJNVP⟩ := exists_justNonVirtuallyPolycyclic_surjection hnonVP
  let := hM
  let : DecidableEq (K ⧸ M) := Classical.decEq _
  have hU : MultiscaleGrowthBounds U R e q n :=
    ⟨by simpa only [(hballs _).2] using h.1,
      fun j hj => by simpa only [(hballs _).2] using h.2 j hj⟩
  obtain ⟨hsymV, hgenV, hV⟩ :=
    multiscale_growth_bounds_surjective_image f hf U hsymU hgenU hU
  refine ⟨M, hM, f, U, U.image f, hf, himage, rfl, hJNVP, hsymV, hgenV, hV, ?_, ?_⟩
  · intro r
    rw [← wordBall_image]
    exact Finset.card_image_le.trans (hballs r).2.le
  · exact hJNVP.wordBall_nonexhaustion (U.image f)

end Vtlean.Finitary
