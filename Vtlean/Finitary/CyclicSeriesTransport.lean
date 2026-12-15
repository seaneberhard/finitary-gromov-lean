import Vtlean.Finitary.CyclicSeries

/-! # Lifting and transporting actual cyclic subnormal series -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- Pull back a cyclic series, starting with a series for the kernel. -/
theorem HasCyclicSeries.comap {K : Subgroup H} (h : HasCyclicSeries K)
    (f : G →* H) (hker : HasCyclicSeries f.ker) : HasCyclicSeries (K.comap f) := by
  induction h with
  | bot => simpa using hker
  | @step A B hle hnormal hcyclic previous ih =>
      have := hnormal
      have := hcyclic
      let p : B.comap f →* B ⧸ A.subgroupOf B :=
        (QuotientGroup.mk' (A.subgroupOf B)).comp (f.subgroupComap B)
      have heq : p.ker = (A.comap f).subgroupOf (B.comap f) := by
        ext x
        change (QuotientGroup.mk' (A.subgroupOf B)) (f.subgroupComap B x) = 1 ↔ _
        exact QuotientGroup.eq_one_iff (f.subgroupComap B x)
      have hn : ((A.comap f).subgroupOf (B.comap f)).Normal := heq ▸ inferInstance
      have hc : IsCyclic ((B.comap f) ⧸ (A.comap f).subgroupOf (B.comap f)) := by
        have := hn
        let e := QuotientGroup.quotientMulEquivOfEq heq.symm
        exact isCyclic_of_injective ((QuotientGroup.kerLift p).comp e.toMonoidHom)
          ((QuotientGroup.kerLift_injective p).comp e.injective)
      exact HasCyclicSeries.step (fun _ hx => hle hx) hn hc ih

/-- Polycyclicity passes to any group embedded in a polycyclic group. -/
theorem IsPolycyclic.of_injective (f : G →* H) (hf : Function.Injective f)
    (h : IsPolycyclic H) : IsPolycyclic G := by
  have hker : HasCyclicSeries f.ker := by
    rw [f.ker_eq_bot hf]
    exact HasCyclicSeries.bot
  simpa [IsPolycyclic] using HasCyclicSeries.comap h f hker

/-- A subgroup carrying an ambient cyclic series is polycyclic as a group. -/
theorem HasCyclicSeries.polycyclic {K : Subgroup G} (h : HasCyclicSeries K) :
    IsPolycyclic K := by
  have hk : HasCyclicSeries K.subtype.ker := by
    rw [K.subtype.ker_eq_bot Subtype.val_injective]
    exact HasCyclicSeries.bot
  simpa [IsPolycyclic] using h.comap K.subtype hk

/-- Homomorphic images preserve finite cyclic subnormal series. -/
theorem HasCyclicSeries.map {K : Subgroup G} (h : HasCyclicSeries K) (f : G →* H) :
    HasCyclicSeries (K.map f) := by
  induction h with
  | bot => simpa using (HasCyclicSeries.bot (G := H))
  | @step A B hle hnormal hcyclic previous ih =>
      have := hnormal
      have := hcyclic
      have heq : (A.subgroupOf B).map (f.subgroupMap B) =
          (A.map f).subgroupOf (B.map f) := by
        ext y
        constructor
        · rintro ⟨x, hx, hxy⟩
          exact ⟨x.val, hx, congrArg Subtype.val hxy⟩
        · rintro ⟨x, hx, hxy⟩
          exact ⟨⟨x, hle hx⟩, hx, Subtype.ext hxy⟩
      have hn : ((A.map f).subgroupOf (B.map f)).Normal := by
        rw [← heq]
        exact hnormal.map _ (f.subgroupMap_surjective B)
      have := hn
      let p : B →* (B.map f) ⧸ (A.map f).subgroupOf (B.map f) :=
        (QuotientGroup.mk' _).comp (f.subgroupMap B)
      have hp : Function.Surjective p :=
        (QuotientGroup.mk'_surjective _).comp (f.subgroupMap_surjective B)
      have hker : A.subgroupOf B ≤ p.ker := by
        intro x hx
        exact (QuotientGroup.eq_one_iff (f.subgroupMap B x)).mpr ⟨x.val, hx, rfl⟩
      have hc : IsCyclic ((B.map f) ⧸ (A.map f).subgroupOf (B.map f)) :=
        isCyclic_of_surjective (QuotientGroup.lift _ p hker)
          (QuotientGroup.lift_surjective_of_surjective _ p hp hker)
      exact HasCyclicSeries.step (Subgroup.map_mono hle) hn hc ih

/-- An internal cyclic series gives the corresponding series in the ambient group. -/
theorem IsPolycyclic.hasCyclicSeries {K : Subgroup G} (h : IsPolycyclic K) :
    HasCyclicSeries K := by
  simpa only [← MonoidHom.range_eq_map, Subgroup.range_subtype] using
    HasCyclicSeries.map h K.subtype

/-- Polycyclicity is closed under group extensions. -/
theorem isPolycyclic_extension (N : Subgroup G) [N.Normal]
    (hN : IsPolycyclic N) (hQ : IsPolycyclic (G ⧸ N)) : IsPolycyclic G := by
  have hk : HasCyclicSeries (QuotientGroup.mk' N).ker := by
    simpa using hN.hasCyclicSeries
  simpa [IsPolycyclic] using HasCyclicSeries.comap hQ (QuotientGroup.mk' N) hk

end Vtlean.Finitary
