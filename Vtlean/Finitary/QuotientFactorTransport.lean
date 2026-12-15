import Vtlean.Finitary.CyclicSeriesTransport

/-! # Transporting finite and polycyclic quotient factors -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- Polycyclicity passes to every surjective homomorphic image. -/
theorem IsPolycyclic.of_surjective (f : G →* H) (hf : Function.Surjective f)
    (h : IsPolycyclic G) : IsPolycyclic H := by
  have hm := HasCyclicSeries.map h f
  rwa [Subgroup.map_top_of_surjective f hf] at hm

/-- Mapping a subgroup inside its parent agrees with viewing the two ambient
images as nested subgroups. -/
theorem subgroupOf_map_factor_eq (f : G →* H) {A B : Subgroup G} (hle : A ≤ B) :
    (A.subgroupOf B).map (f.subgroupMap B) = (A.map f).subgroupOf (B.map f) := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x.val, hx, congrArg Subtype.val hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hle hx⟩, hx, Subtype.ext hxy⟩

/-- Normality of a factor survives passage to homomorphic images. -/
theorem subgroupOf_map_factor_normal (f : G →* H) {A B : Subgroup G} (hle : A ≤ B)
    (hn : (A.subgroupOf B).Normal) : ((A.map f).subgroupOf (B.map f)).Normal := by
  rw [← subgroupOf_map_factor_eq f hle]
  exact hn.map _ (f.subgroupMap_surjective B)

/-- The original quotient factor surjects onto the quotient factor of the
images. No surjectivity assumption on the ambient homomorphism is needed. -/
theorem exists_quotient_factor_surjection (f : G →* H) {A B : Subgroup G}
    [(A.subgroupOf B).Normal] [((A.map f).subgroupOf (B.map f)).Normal] :
    ∃ q : (B ⧸ A.subgroupOf B) →* ((B.map f) ⧸ (A.map f).subgroupOf (B.map f)),
      Function.Surjective q := by
  let p : B →* (B.map f) ⧸ (A.map f).subgroupOf (B.map f) :=
    (QuotientGroup.mk' _).comp (f.subgroupMap B)
  have hp : Function.Surjective p :=
    (QuotientGroup.mk'_surjective _).comp (f.subgroupMap_surjective B)
  have hker : A.subgroupOf B ≤ p.ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff (f.subgroupMap B x)).mpr ⟨x.val, hx, rfl⟩
  exact ⟨QuotientGroup.lift _ p hker, QuotientGroup.lift_surjective_of_surjective _ p hp hker⟩

end Vtlean.Finitary
