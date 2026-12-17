/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
/- Adapted from Anish Gupta’s GrowthGap.LayerLinear
(revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5, Apache-2.0).
The dimensional induction and its numerical budgets have been modified. -/
module
public import PowerGap.Linear
public import GrowthGap.LayerWords

/-! Control every action modulo a prime with the improved bound on
finite soluble linear groups. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Length
open BGT.LinearLength Module Classical

section Mod
open BGT.Layers Submodule
open scoped Pointwise

variable {G A : Type} [Group G] [AddCommGroup A] {m n i p : ℕ}

theorem field_bound {K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (sol : Subgroup.derivedSeries G i ≤ ρ.ker)
    {F : Fin n → V} (full : span K (Set.range F) = ⊤) (le : n ≤ m) :
    Subgroup.derivedSeries G (fee m) ≤ ρ.ker := by
  let : Module.Finite K V := ⟨full ▸ fg_span (Set.finite_range F)⟩
  let : Finite V := Module.finite_of_finite K
  let : Finite (End K V) := Finite.of_injective _ LinearMap.coe_injective
  let : Finite (End K V)ˣ := Finite.of_injective _ Units.val_injective
  let : Group.IsSolvable ρ.asGroupHom.range := by
    refine ⟨i,?_⟩
    rw [← Subgroup.map_derivedSeries_eq ρ.asGroupHom.rangeRestrict_surjective]
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Subtype.ext (Units.ext (MonoidHom.mem_ker.mp (sol hx)))
  have size := finrank_le_of_span_eq_top full
  rw [Fintype.card_fin] at size
  exact (Subgroup.derivedSeries_antitone G (fee_mono (size.trans le))).trans
    (pull_image ρ (step_dimension (imageRep ρ) (earlier _)))

theorem prime_bound [Fact p.Prime] [Module (ZMod p) A] (ρ : Representation ℤ G A)
    (act : ∀ a ∈ Subgroup.derivedSeries G i, ∀ x : A, ρ a x = x) {F : Fin n → A}
    (sp : span ℤ (Set.range F) = ⊤) (le : n ≤ m)
    {g : G} (hg : g ∈ Subgroup.derivedSeries G (fee m)) (x : A) : ρ g x = x := by
  have t : Subgroup.derivedSeries G i ≤ (toPrime p ρ).ker := fun a ha => ker_iff.mpr (act a ha)
  exact ker_iff.mp (field_bound _ t (prime_full (p := p) sp) le hg) x

theorem reduce_prime [Fact p.Prime] (ρ : Representation ℤ G A) (sol : Subgroup.derivedSeries G i ≤ ρ.ker)
    {F : Fin n → A} (full : span ℤ (Set.range F) = ⊤) (le : n ≤ m)
    {g : G} (hg : g ∈ Subgroup.derivedSeries G (fee m)) (x : A) :
    ρ g x - x ∈ (p : ℤ) • (⊤ : Submodule ℤ A) := by
  let P := (p : ℤ) • (⊤ : Submodule ℤ A)
  have st : ∀ a : G, P ≤ P.comap (ρ a) := by
    intro a y hy
    obtain ⟨z,_,rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hy
    change ρ a _ ∈ P
    rw [map_smul]
    exact smul_mem_pointwise_smul _ _ _ trivial
  let : Module (ZMod p) (A ⧸ P) := AddCommGroup.zmodModule (n := p) (by
    intro y
    obtain ⟨z,rfl⟩ := P.mkQ_surjective y
    rw [← Nat.cast_smul_eq_nsmul ℤ,← map_smul,mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero P).mpr (smul_mem_pointwise_smul _ _ _ trivial))
  have sp : span ℤ (Set.range (P.mkQ ∘ F)) = ⊤ := by
    rw [Set.range_comp,← map_span,full,Submodule.map_top,LinearMap.range_eq_top_of_surjective _
      P.mkQ_surjective]
  have act : ∀ a ∈ Subgroup.derivedSeries G i, ∀ y, ρ.quotient P st a y = y := by
    intro a ha y
    obtain ⟨z,rfl⟩ := P.mkQ_surjective y
    change P.mkQ (ρ a z) = P.mkQ z
    rw [MonoidHom.mem_ker.mp (sol ha),one_apply_eq_self]
  exact (Submodule.Quotient.eq P).mp
    (prime_bound (p := p) (ρ.quotient P st) act sp le hg (P.mkQ x))

end Mod

end BGT.Gap.Power.Length
