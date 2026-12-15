import Vtlean.NonVN.Unipotent

/-!
# Quantitative cyclic extension at the common radius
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

theorem cyclic_join (ht : t ∈ normalizer (N:Set G)) :
    CyclicBy N (N ⊔ zpowers t) t := by
  let B : Subgroup G := {
    carrier := {x | ∃ n : ℤ, (t^n)⁻¹*x ∈ N}
    one_mem' := ⟨0,by simp⟩
    mul_mem' := by
      rintro x y ⟨n,hx⟩ ⟨m,hy⟩
      refine ⟨n+m,?_⟩
      have hi := (normalizer (N:Set G)).inv_mem ((normalizer (N:Set G)).zpow_mem ht m)
      have he := N.mul_mem ((mem_normalizer_iff.mp hi _).mp hx) hy
      rw [zpow_add,mul_inv_rev]
      simpa [mul_assoc] using he
    inv_mem' := by
      rintro x ⟨n,hx⟩
      refine ⟨-n,?_⟩
      have hi := (normalizer (N:Set G)).zpow_mem ht n
      simpa [mul_assoc] using (mem_normalizer_iff.mp hi _).mp (N.inv_mem hx) }
  have hn : N ≤ B := fun x hx => ⟨0,by simpa⟩
  have hu : t ∈ B := ⟨1,by simp⟩
  exact ⟨(le_sup_right : zpowers t ≤ N ⊔ zpowers t) (mem_zpowers t),
    fun _ h => (sup_le hn (zpowers_le.mpr hu)) h⟩

theorem join_normal (ht : t ∈ normalizer (N:Set G)) :
    (N.subgroupOf (N ⊔ zpowers t)).Normal :=
  (normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
    (sup_le le_normalizer (zpowers_le.mpr ht))

theorem join_abelian (ht : t ∈ normalizer (N:Set G)) :
    ⁅N ⊔ zpowers t,N ⊔ zpowers t⁆ ≤ N := by
  let L := N ⊔ zpowers t
  have hL : L ≤ normalizer (N:Set G) := sup_le le_normalizer (zpowers_le.mpr ht)
  have hh : ⁅N,L⁆ ≤ N := le_normalizer_iff_commutator_le_left.mp hL
  have ht' : t ∈ L := (le_sup_right : zpowers t ≤ L) (mem_zpowers t)
  have hc : L ≤ modCenter N {t} := by
    refine sup_le ?_ (zpowers_le.mpr ⟨ht,?_⟩)
    · intro x hx
      exact ⟨le_normalizer hx,by
        rintro y (rfl : y = t)
        exact hh (commutator_mem_commutator hx ht')⟩
    · rintro y (rfl : y = t)
      simp
  have ha : L ≤ modCenter N (L:Set G) :=
    sup_le (fun x hx => ⟨le_normalizer hx,commutator_le.mp hh x hx⟩)
      (zpowers_le.mpr ⟨ht,fun y hy => by
        rw [←commutatorElement_inv]
        exact N.inv_mem ((mem_modCenter.mp (hc hy)).2 _ rfl)⟩)
  exact commutator_le.mpr fun x hx => (mem_modCenter.mp (ha hx)).2

theorem nilpotent_lift (hS : Slow J t (13^r) S)
    (hn : N ≤ J) (hf : N.relIndex J ≠ 0) (hN : Group.IsNilpotent N)
    (hc : CyclicSeries N r) (ht : t ∈ normalizer (N:Set G)) :
    ∃ p : ℕ, 0 < p ∧ Group.IsNilpotent (N ⊔ zpowers (t^p) : Subgroup G) := by
  obtain ⟨p,hp,h⟩ := (all_stages hS hn hf hc ht).periods ht
  obtain ⟨n,hn⟩ := h p dvd_rfl
  have ht' := (normalizer (N:Set G)).pow_mem ht p
  exact ⟨p,hp,hall_relative le_sup_left (join_normal ht') hN (join_abelian ht') hn⟩

/-- A version of the cyclic extension estimate sufficient at the common
radius. The lower radius threshold here is exponential in both d and r.
No torsion-freeness, finite quotient bound or injectivity hypothesis is
imposed on the given group. -/
theorem cyclic_extension (hle : J ≤ K) (hn : (J.subgroupOf K).Normal)
    (hs : CyclicBy J K t) (hu : closure (U:Set G) = J) (hv : BoundedVN J r)
    (hd : 1 ≤ d) (hx : 1 ≤ X) (hl : 200*(d+r) ≤ log X)
    (hb : ((ball (extend U t) X).card:ℝ) ≤ X^d) : BoundedVN K (r+1) := by
  have ht : t ∈ normalizer (J:Set G) := (normal_subgroupOf_iff_le_normalizer hle).mp hn hs.1
  obtain ⟨N,_,hfin,hN,q,hq,hqr⟩ := hv
  obtain ⟨A,ha,hj,hf,htA⟩ := invariant_core hq hfin ht
  obtain ⟨s,hS,hq'⟩ := restrict_series hq ha
  have hs' := hq'.trans hqr
  have hl' : 200*(d+s) ≤ log X :=
    le_trans (by gcongr) hl
  obtain ⟨W,hw⟩ := slow ht hu hd hx hl' hb
  have hA : Group.IsNilpotent A :=
    (Group.isNilpotent_congr (subgroupOfEquivOfLe ha)).mp inferInstance
  obtain ⟨p,hp,hp'⟩ := nilpotent_lift hw hj hf hA hS htA
  let B := A ⊔ zpowers (t^p)
  have hle' : A ≤ B := le_sup_left
  have ht' : t^p ∈ B := (le_sup_right : zpowers (t^p) ≤ B) (mem_zpowers _)
  have hf' : B.relIndex J ≠ 0 := fun h => hf (relIndex_eq_zero_of_le_left hle' h)
  have hn' := (normalizer (A:Set G)).pow_mem htA p
  refine ⟨B,sup_le (hj.trans hle) (zpowers_le.mpr (K.pow_mem hs.1 _)),
    finite_lift hle hn hs hf' hp ht',hp',_,.snoc hS hle' (join_normal hn') (cyclic_join hn'),?_⟩
  unfold cost
  split <;> omega

end Extension

end Vtlean.NonVN
