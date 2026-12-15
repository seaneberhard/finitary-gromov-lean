import Vtlean.NonVN.Stages
import Vtlean.NonVN.Lattice

/-!
# A common power that acts unipotently on the abelianization

At a maximal layer the quotient cannot have a nontrivial periodic
element. The orbit bound forces precisely such an element whenever
the quotient is nontrivial.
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

open scoped commutatorElement
variable {A : Subgroup G}

theorem restrict_invariant (ht : t ∈ normalizer (N:Set G))
    (ha : t ∈ normalizer (A:Set G)) :
    (A.subgroupOf N).map (restrictAction ht).toMonoidHom = A.subgroupOf N := by
  have h (x : N) : x ∈ A.subgroupOf N ↔ restrictAction ht x ∈ A.subgroupOf N :=
    mem_normalizer_iff.mp ha x
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x).mp hx
  · intro y hy
    obtain ⟨x,rfl⟩ := (restrictAction ht).surjective y
    exact mem_map.mpr ⟨x,(h x).mpr hy,rfl⟩

theorem enlarge_proper (h : Slow J t (13^r) S)
    (hle : N ≤ J) (hfin : N.relIndex J ≠ 0) (hc : CyclicSeries N r)
    (ht : t ∈ normalizer (N:Set G))
    (ha : Stages N t A) (hlt : ¬N ≤ A) :
    ∃ B, A < B ∧ Stages N t B := by
  let L := A.subgroupOf N
  have hn : L.Normal := (normal_subgroupOf_iff_le_normalizer ha.inside_kernel).mpr
    (normalizes_layer ha.above ha.inside_kernel)
  have hcom : commutator N ≤ L := by
    rw [←map_le_map_iff_of_injective N.subtype_injective,map_subtype_commutator,
      map_subgroupOf_eq_of_le ha.inside_kernel]
    exact ha.above
  have : IsMulCommutative (N ⧸ L) := Normal.quotient_commutative_iff_commutator_le.mpr hcom
  let _ : CommGroup (N ⧸ L) := { (inferInstance : Group (N ⧸ L)) with mul_comm := mul_comm' }
  have : Nontrivial (N ⧸ L) := QuotientGroup.nontrivial_iff.mpr
    (mt subgroupOf_eq_top.mp hlt)
  have : Group.FG N := (Group.fg_iff_subgroup_fg _).mpr (cyclic_fg hc)
  let f := QuotientGroup.mk' L
  let σ := QuotientGroup.congr L L (restrictAction ht) (restrict_invariant ht (ha.invariant ht))
  have he (x : N) : σ (f x) = f (restrictAction ht x) :=
    QuotientGroup.congr_mk' _ _ _ _ x
  obtain ⟨q,hq,m,hm,hfixed⟩ := periodic_quotient h hle hfin hc ht f
    (QuotientGroup.mk'_surjective L) σ he
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L q
  have hx : (x:G) ∉ A := fun h => hq ((QuotientGroup.eq_one_iff x).mpr h)
  apply ha.enlarge ht x.property hx hm
  rw [induced_pow ht f σ he] at hfixed
  have hi : (restrictAction ht ^ m) x / x ∈ L := QuotientGroup.eq_iff_div_mem.mp hfixed
  change (↑((restrictAction ht ^ m) x):G) / (x:G) ∈ A at hi
  rwa [action_pow,div_eq_mul_inv,←commutatorElement_def] at hi

theorem all_stages (h : Slow J t (13^r) S)
    (hle : N ≤ J) (hfin : N.relIndex J ≠ 0) (hc : CyclicSeries N r)
    (ht : t ∈ normalizer (N:Set G)) : Stages N t N := by
  obtain ⟨A,hm⟩ := maximal hc (Stages N t) (fun _ ha => ha.inside_kernel) ⟨_,.base⟩
  by_cases ha : N ≤ A
  · exact (le_antisymm hm.1.inside_kernel ha) ▸ hm.1
  · obtain ⟨B,hb,hB⟩ := enlarge_proper h hle hfin hc ht hm.1 ha
    exact (hb.ne (hm.eq_of_le hB hb.le)).elim

end Extension

end Vtlean.NonVN
