import Vtlean.NonVN.Ascent

/-!
# Subgroups inherit cyclic series with at most as many infinite factors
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

theorem cyclic_restrict (h : CyclicBy J K t) (hn : (J.subgroupOf K).Normal)
    (hu : N ≤ K) : ∃ u, CyclicBy (J ⊓ N) N u := by
  let p := QuotientGroup.mk' (J.subgroupOf K)
  let y : K := ⟨t,h.1⟩
  have : IsCyclic (K ⧸ J.subgroupOf K) := by
    refine ⟨⟨p y,?_⟩⟩
    intro a
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨n,he⟩ := h.2 x x.property
    exact ⟨n,by dsimp only; rw [←map_zpow]; exact QuotientGroup.eq.mpr he⟩
  let A := (N.subgroupOf K).map p
  obtain ⟨v,hv⟩ := A.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  have hm : v ∈ A := hv ▸ mem_zpowers v
  obtain ⟨u,hu',rfl⟩ := mem_map.mp hm
  have hN : (u:G) ∈ N := hu'
  refine ⟨u,hN,fun x hx => ?_⟩
  let x' : K := ⟨x,hu hx⟩
  have hp : p x' ∈ A := mem_map.mpr ⟨x',hx,rfl⟩
  rw [←hv,mem_zpowers_iff] at hp
  obtain ⟨n,hn⟩ := hp
  rw [←map_zpow] at hn
  have hh : (u ^ n)⁻¹*x' ∈ J.subgroupOf K := QuotientGroup.eq.mp hn
  exact ⟨n,hh,N.mul_mem (N.inv_mem (N.zpow_mem hN n)) hx⟩

theorem cyclic_sup (h : CyclicBy J K t) (hle : J ≤ K) : J ⊔ zpowers t = K := by
  refine le_antisymm (sup_le hle (zpowers_le.mpr h.1)) ?_
  intro x hx
  obtain ⟨n,hn⟩ := h.2 x hx
  have ht : t ∈ J ⊔ zpowers t := (le_sup_right : zpowers t ≤ J ⊔ zpowers t) (mem_zpowers _)
  have hm : (t^n)⁻¹*x ∈ J ⊔ zpowers t := (le_sup_left : J ≤ J ⊔ zpowers t) hn
  simpa using (J ⊔ zpowers t).mul_mem ((J ⊔ zpowers t).zpow_mem ht n) hm

theorem restrict_series (h : CyclicSeries J r) (hN : N ≤ J) :
    ∃ q, CyclicSeries N q ∧ q ≤ r := by
  induction h generalizing N with
  | bot =>
    rw [bot_unique hN]
    exact ⟨0,.bot,le_rfl⟩
  | @snoc A B q t _ hab hn hs ih =>
    obtain ⟨m,hm,hl⟩ := ih (N:=A ⊓ N) inf_le_left
    obtain ⟨u,hu⟩ := cyclic_restrict hs hn hN
    have he : ((A ⊓ N).subgroupOf N).Normal := by
      refine (normal_subgroupOf_iff inf_le_right).mpr ?_
      intro a b ha hb
      exact ⟨(normal_subgroupOf_iff hab).mp hn _ _ ha.1 (hN hb),
        N.mul_mem (N.mul_mem hb ha.2) (N.inv_mem hb)⟩
    refine ⟨_,.snoc hm inf_le_right he hu,Nat.add_le_add hl ?_⟩
    unfold cost
    rw [inf_relIndex_right]
    split
    · rename_i hi
      simp [relIndex_eq_zero_of_le_right hN hi]
    · exact Nat.zero_le _

theorem cyclic_fg (h : CyclicSeries J r) : J.FG := by
  induction h with
  | bot => exact FG.bot
  | @snoc A B q t _ hab _ hs ih =>
    rw [←cyclic_sup hs hab,zpowers_eq_closure]
    exact ih.sup ((fg_iff _).mpr ⟨_,rfl,Set.finite_singleton t⟩)

theorem subgroup_fg (h : CyclicSeries J r) (hn : N ≤ J) : N.FG := by
  obtain ⟨_,hN,_⟩ := restrict_series h hn
  exact cyclic_fg hN

/-- The noetherian property needed to finish an increasing central series. -/
theorem maximal (h : CyclicSeries N r) (P : Subgroup G → Prop)
    (hm : ∀ A, P A → A ≤ N) (hne : ∃ A, P A) : ∃ A, Maximal P A := by
  obtain ⟨A,hA⟩ := hne
  suffices ∃ B, A ≤ B ∧ Maximal P B by exact this.imp (fun _ hx => hx.2)
  apply zorn_le_nonempty₀ {B | P B} _ A hA
  intro c hc hd C hC
  have : Nonempty c := ⟨⟨C,hC⟩⟩
  let F : c → Subgroup G := Subtype.val
  have hF : Directed (· ≤ ·) F := hd.directedOn.directed_val
  have hs : iSup F ≤ N := iSup_le fun i => hm _ (hc i.property)
  obtain ⟨U,hu⟩ := subgroup_fg h hs
  have hi (x : U) : ∃ i : c, (x:G) ∈ F i := by
    rw [←Subgroup.mem_iSup_of_directed hF,←hu]
    exact subset_closure x.property
  choose f hf using hi
  obtain ⟨i,hi⟩ := hF.finite_le f
  have hle : iSup F ≤ F i := by
    rw [←hu]
    exact (closure_le _).mpr fun x hx => hi ⟨x,hx⟩ (hf ⟨x,hx⟩)
  exact ⟨F i,hc i.property,fun B hB => (le_iSup F ⟨B,hB⟩).trans hle⟩

theorem subgroup_of_series (h : CyclicSeries J r) (hj : J ≤ N) :
    CyclicSeries (J.subgroupOf N) r := by
  induction h with
  | bot => rw [bot_subgroupOf]; exact .bot
  | @snoc A B q t _ hab hn hs ih =>
    have ha := hab.trans hj
    have hle := subgroupOf_mono N hab
    have hn' : ((A.subgroupOf N).subgroupOf (B.subgroupOf N)).Normal := by
      apply (normal_subgroupOf_iff hle).mpr
      intro x y hx hy
      exact (normal_subgroupOf_iff hab).mp hn x y hx hy
    let u : N := ⟨t,hj hs.1⟩
    have hu : CyclicBy (A.subgroupOf N) (B.subgroupOf N) u := by
      refine ⟨hs.1,fun y hy => ?_⟩
      obtain ⟨n,he⟩ := hs.2 y hy
      exact ⟨n,he⟩
    have hc : cost (A.subgroupOf N) (B.subgroupOf N) = cost A B := by
      unfold cost
      rw [relIndex_subgroupOf hj]
    rw [←hc]
    exact .snoc (ih ha) hle hn' hu

end Extension

end Vtlean.NonVN
