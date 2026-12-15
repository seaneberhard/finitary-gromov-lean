import Vtlean.NonVN.Inherited

/-!
# Finite-index power subgroups preserved by conjugation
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

open scoped Classical

theorem representatives (h : N.relIndex J ≠ 0) : ∃ F : Finset G, Covered F N J := by
  let Q := J ⧸ N.subgroupOf J
  have : Finite Q := finiteIndex_iff_finite_quotient.mp (finiteIndex_iff.mpr h)
  let f : Q → G := fun q => q.out.val
  obtain ⟨F,hF⟩ := (Set.finite_range f).exists_finset_coe
  refine ⟨F,?_⟩
  intro x hx
  let y : J := ⟨x,hx⟩
  let q : Q := QuotientGroup.mk y
  have hf : f q ∈ (F:Set G) := hF.symm ▸ Set.mem_range_self q
  exact ⟨f q,hf,q.out.property,
    show q.out⁻¹*y ∈ N.subgroupOf J from QuotientGroup.eq.mp q.out_eq⟩

theorem split_exp (n : ℤ) (hm : 0 < M) :
    ∃ (i : ℕ) (q : ℤ), i < M ∧ (i:ℤ) + M*q = n := by
  have h : 0 < (M:ℤ) := by exact_mod_cast hm
  refine ⟨(n % M).toNat,n/M,?_,?_⟩
  · have hlt := Int.emod_lt_of_pos n h
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')]
    exact Int.emod_add_mul_ediv _ _

theorem finite_lift (hle : J ≤ K) (hn : (J.subgroupOf K).Normal)
    (hs : CyclicBy J K t) (hi : N.relIndex J ≠ 0)
    (hm : 0 < M) (ht : t^M ∈ N) : N.relIndex K ≠ 0 := by
  obtain ⟨F,hF⟩ := representatives hi
  let B := (Finset.range M).image (fun i => t^i) * F
  suffices Covered B N K from this.finite
  intro x hx
  obtain ⟨n,hx'⟩ := hs.2 x hx
  obtain ⟨i,q,hi,rfl⟩ := split_exp n hm
  let z := (t^M)^q
  have hq : z ∈ K := K.zpow_mem (K.pow_mem hs.1 _) _
  have hz : z ∈ N := N.zpow_mem ht _
  rw [zpow_add,zpow_natCast,zpow_mul,zpow_natCast,mul_inv_rev, mul_assoc] at hx'
  have hJ : (t^i)⁻¹*x*z⁻¹ ∈ J := by
    have hh := (normal_subgroupOf_iff hle).mp hn _ z hx' hq
    change z*(z⁻¹*((t^i)⁻¹*x))*z⁻¹ ∈ J at hh
    rwa [mul_inv_cancel_left] at hh
  obtain ⟨u,hu,hu',hy⟩ := hF _ hJ
  refine ⟨t^i*u,Finset.mem_mul.mpr ⟨t^i,Finset.mem_image.mpr
    ⟨i,Finset.mem_range.mpr hi,rfl⟩,u,hu,rfl⟩,K.mul_mem (K.pow_mem hs.1 _) (hle hu'),?_⟩
  have hh := N.mul_mem hy hz
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] using hh

theorem contains_powers (h : CyclicSeries J r) (hm : 0 < M)
    (hp : ∀ x ∈ J, x^M ∈ N) : N.relIndex J ≠ 0 := by
  induction h with
  | bot => simp
  | snoc _ hab hn hs ih =>
    exact finite_lift hab hn hs (ih (fun x hx => hp x (hab hx))) hm (hp _ hs.1)

/-- A finite-index invariant subgroup, obtained without choosing cosets
in the larger group and without passing to a large power of the action. -/
theorem invariant_core (h : CyclicSeries N r) (hn : N.relIndex J ≠ 0)
    (ht : t ∈ normalizer (J:Set G)) :
    ∃ A : Subgroup G, A ≤ N ∧ A ≤ J ∧ A.relIndex J ≠ 0 ∧ t ∈ normalizer (A:Set G) := by
  let m := Nat.factorial (N.relIndex J)
  let X := (fun x : G => x^m) '' (J:Set G)
  let A := closure X
  have hp (x : G) (hx : x ∈ J) : x^m ∈ A := subset_closure ⟨x,hx,rfl⟩
  have ha : A ≤ N ⊓ J := by
    apply (closure_le _).mpr
    rintro _ ⟨x,hx,rfl⟩
    exact pow_mem_of_relIndex_ne_zero_of_dvd hn hx (fun _ => Nat.dvd_factorial)
  have hconj {g : G} (hg : g ∈ normalizer (J:Set G)) (x : G) (hx : x ∈ A) :
      g*x*g⁻¹ ∈ A := by
    let f := (MulAut.conj g).toMonoidHom
    have he : A.map f ≤ A := by
      rw [show A = closure X by rfl,MonoidHom.map_closure]
      apply (closure_le _).mpr
      rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rw [map_pow]
      exact hp _ ((mem_normalizer_iff.mp hg _).mp hy)
    exact he (mem_map.mpr ⟨x,hx,rfl⟩)
  refine ⟨A,ha.trans inf_le_left,ha.trans inf_le_right,?_,mem_normalizer_iff.mpr ?_⟩
  · obtain ⟨q,hq,_⟩ := restrict_series h (N:=N ⊓ J) inf_le_left
    exact relIndex_ne_zero_trans (contains_powers hq (Nat.factorial_pos (N.relIndex J))
      (fun x hx => hp x hx.2)) (by rwa [inf_relIndex_right])
  · intro x
    refine ⟨hconj ht x,fun hx => ?_⟩
    simpa [mul_assoc] using hconj ((normalizer (J:Set G)).inv_mem ht) _ hx

end Extension

end Vtlean.NonVN
