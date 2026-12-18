/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioUniform
public import PowerGap.Common

/-! The uniform relative estimate for a finite, possibly asymmetric generating set in any universe. The denominator includes the identity and inverse letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {F : Type} [Group F]
  {α β c R : ℝ} {n : ℕ}

def logRatio (A : Finset G) (R : ℝ) :=
  log (((ball A R).card:ℝ)/(marking A).card)

/-- The same finite set works for all common positive powers. -/
def Powers (G : Type u) [Group G] (n : ℕ) : Prop :=
  ∃ T : Finset G, T.card ≤ n ∧ ∀ p : ℕ, 0 < p →
    (Subgroup.closure ((fun x : G => x^p) '' (T:Set G))).FiniteIndex

theorem push_powers [DecidableEq F] (e : F ≃* G) (rank : PowerRank (⊤ : Subgroup F) n) :
    Powers G n := by
  classical
  obtain ⟨T,_,small,powers⟩ := rank
  refine ⟨T.image e,card_image_le.trans small,?_⟩
  intro p pos
  let U := T.image (fun x => x^p)
  have eq : (fun x : G => x^p) '' ((T.image e):Set G) =
      e.toMonoidHom '' (U:Set F) := by
    simp only [U,Finset.coe_image,Set.image_image,MulEquiv.coe_toMonoidHom,map_pow]
  rw [eq,← MonoidHom.map_closure]
  let fi : (Subgroup.closure (U:Set F)).FiniteIndex := (powers p pos).finiteIndex
  exact Subgroup.FiniteIndex.map_of_surjective _
    (show Function.Surjective e.toMonoidHom from e.surjective)

theorem push_virtual (e : F ≃* G) (virt : Virtual (⊤ : Subgroup F)) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨N,_,index,nil⟩ := virt
  let fi := index.finiteIndex
  refine ⟨N.map e.toMonoidHom,Group.nilpotent_of_mulEquiv
    (N.equivMapOfInjective e.toMonoidHom e.injective),?_⟩
  exact Subgroup.FiniteIndex.map_of_surjective N
    (show Function.Surjective e.toMonoidHom from e.surjective)

structure Result (A : Finset G) (R : ℝ) : Prop where
  series : SeriesAt (ball A (witness R)) ⊤
  virtual : Group.IsVirtuallyNilpotent G
  powers : Powers G ⌊2*logRatio A R/log R⌋₊

open Classical in
theorem model_ratio (A : Finset G) (e : F ≃* G) [DecidableEq F] {T : Finset F}
    (b : ∀ r : ℕ, (T^r).image e = ball A r) (R : ℝ) :
    rel T R = logRatio A R := by
  classical
  have eq : (T^⌊R⌋₊).image e = ball A R := by rw [b]; simp [ball]
  have size : (T^⌊R⌋₊).card = (ball A R).card := by
    rw [← eq,card_image_of_injective _ e.injective]
  have a : T.image e = marking A := by simpa [ball] using b 1
  have t : T.card = (marking A).card := by rw [← a,card_image_of_injective _ e.injective]
  rw [rel,logRatio,size,t]

theorem Full.result (h : Full α c) (bp : 0 < β) (le : β ≤ α)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤) (hr : 2 ≤ R)
    (cap : logRatio A R ≤ c*(log R)^β) : Result A R := by
  classical
  obtain ⟨F,inst,e,T,s,t,b⟩ := small_model A top
  have a := model_ratio A e b R
  obtain ⟨sh,rank,virt⟩ := h bp le hr T s (a.le.trans cap)
  rw [t] at sh rank virt
  rw [a] at rank
  have series := (series_of_short sh).map e.toMonoidHom
  rw [← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr
    (show Function.Surjective e.toMonoidHom from e.surjective)] at series
  exact ⟨by rw [← b]; exact series,push_virtual e virt,push_powers e rank⟩

end BGT.Gap.Power.Ratio
