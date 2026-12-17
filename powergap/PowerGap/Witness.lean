/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import GrowthGap.ShortChain

/-! An explicit short subnormal series in arbitrary universes. The two
options are a complete set of coset representatives or a single
cyclic generator in the prescribed ball. The trivial subgroup is
always the first term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Subgroup
universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F]
  {B C : Finset G} {H K : Subgroup G}

def StepAt (B : Finset G) (H K : Subgroup G) : Prop :=
  (∀ x ∈ K, ∃ t ∈ B, t ∈ K ∧ t⁻¹*x ∈ H) ∨
  (∃ g ∈ B, g ∈ K ∧ ∀ x ∈ K, ∃ i : ℤ, (g^i)⁻¹*x ∈ H)

inductive SeriesAt (B : Finset G) : Subgroup G → Prop
  | start : SeriesAt B ⊥
  | step {H K : Subgroup G} (prev : SeriesAt B H) (sub : H ≤ K)
      (norm : K ≤ normalizer H) (witness : StepAt B H K) : SeriesAt B K

theorem SeriesAt.mono (s : SeriesAt B H) (le : B ⊆ C) : SeriesAt C H := by
  induction s with
  | start => exact .start
  | step _ sub norm w ih =>
    apply ih.step sub norm
    rcases w with h|⟨g,hg,y⟩
    · left
      intro x hx
      obtain ⟨t,ht,y⟩ := h x hx
      exact ⟨t,le ht,y⟩
    exact .inr ⟨g,le hg,y⟩

theorem SeriesAt.map [DecidableEq F] (s : SeriesAt B H) (q : G →* F) :
    SeriesAt (B.image q) (H.map q) := by
  induction s with
  | start => rw [Subgroup.map_bot]; exact .start
  | @step H K _ sub norm w ih =>
    apply ih.step (Subgroup.map_mono sub) ((Subgroup.map_mono norm).trans (H.le_normalizer_map q))
    rcases w with h|⟨g,hg,m,p⟩
    · left
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,ht,tk,y⟩ := h x hx
      exact ⟨q t,mem_image_of_mem q ht,mem_map_of_mem q tk,_,y,by rw [map_mul,map_inv]⟩
    right
    refine ⟨q g,mem_image_of_mem q hg,mem_map_of_mem q m,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩ := p x hx
    exact ⟨j,_,hj,by rw [map_mul,map_inv,map_zpow]⟩

/-- Each intermediate subgroup has generators in the same ball. -/
theorem SeriesAt.inside (s : SeriesAt B H) :
    ∃ Y : Finset G, Y ⊆ B ∧ Subgroup.closure (Y : Set G) = H := by
  classical
  induction s with
  | start => exact ⟨∅,empty_subset _,by simp⟩
  | @step H K _ sub _ w ih =>
    obtain ⟨Y,ys,e⟩ := ih
    let X := B.filter (· ∈ K)
    let L := Subgroup.closure (X : Set G)
    have take (x : G) (h : x ∈ B) (m : x ∈ K) : x ∈ L :=
      Subgroup.subset_closure (show x ∈ X from mem_filter.mpr ⟨h,m⟩)
    have prev : H ≤ L := by
      rw [← e]
      apply (Subgroup.closure_le _).mpr
      intro x hx
      exact take x (ys hx) (sub (e ▸ (Subgroup.subset_closure hx : x ∈ Subgroup.closure (Y:Set G))))
    refine ⟨X,filter_subset _ _,le_antisymm
      ((Subgroup.closure_le _).mpr fun _ hx => (mem_filter.mp hx).2) ?_⟩
    intro x hx
    rcases w with h|⟨g,hg,mg,p⟩
    · obtain ⟨t,ht,mt,y⟩ := h x hx
      simpa only [mul_inv_cancel_left] using L.mul_mem (take t ht mt) (prev y)
    obtain ⟨i,hi⟩ := p x hx
    simpa only [mul_inv_cancel_left] using L.mul_mem (L.zpow_mem (take g hg mg) i) (prev hi)

/-- For a nonabelian simple group the last strict step must be a cover.
This argument does not assume the group is finite. -/
theorem SeriesAt.simple [IsSimpleGroup G] (s : SeriesAt B H)
    (na : ¬ IsMulCommutative G) (top : H = ⊤) : ∀ x : G, x ∈ B := by
  induction s with
  | start => exact False.elim (bot_ne_top top)
  | @step H K _ _ norm w ih =>
    subst K
    have : H.Normal := normalizer_eq_top_iff.mp (top_unique norm)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with z|t
    · subst H
      rcases w with h|⟨g,_,_,p⟩
      · intro x
        obtain ⟨t,ht,_,y⟩ := h x trivial
        exact inv_mul_eq_one.mp (mem_bot.mp y) ▸ ht
      have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,top_unique (by
        intro x _
        obtain ⟨i,hi⟩ := p x trivial
        exact mem_zpowers_iff.mpr ⟨i,inv_mul_eq_one.mp (mem_bot.mp hi)⟩)⟩
      exact False.elim (na IsCyclic.isMulCommutative)
    exact ih t

section Small
variable {J : Type} [Group J] {A : Finset J} {U : Subgroup J}

theorem series_of_short (s : ShortChain A U) : SeriesAt A U := by
  induction s with
  | start sh =>
    refine SeriesAt.start.step bot_le (by rw [normalizer_eq_top]; exact le_top) (.inl ?_)
    exact fun x hx => ⟨x,sh _ hx,hx,by simp⟩
  | @cover H K _ sub norm c ih =>
    apply ih.step sub norm
    left
    intro x hx
    obtain ⟨t,ht,m⟩ := c _ hx
    refine ⟨t,ht,?_,m⟩
    simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using K.mul_mem hx (K.inv_mem (sub m))
  | @cyclic Y g _ _ hg norm ih =>
    apply ih.step (base_le _ _) (extend_le Subgroup.le_normalizer norm)
    refine .inr ⟨g,hg,extension_mem _ _,?_⟩
    intro x hx
    obtain ⟨i,y,hy,rfl⟩ := extend_form norm hx
    exact ⟨i,by simpa only [inv_mul_cancel_left] using hy⟩

theorem short_of_series (s : SeriesAt A U) (one : (1:J) ∈ A) : ShortChain A U := by
  induction s with
  | start => exact .start fun _ hx => (mem_bot.mp hx).symm ▸ one
  | @step H K prev le norm w ih =>
    rcases w with h|⟨g,hg,m,p⟩
    · apply ih.cover le norm
      intro x hx
      obtain ⟨t,ht,_,y⟩ := h _ hx
      exact ⟨t,ht,y⟩
    have eq : extendBy H g = K := by
      apply le_antisymm (extend_le le m)
      intro x hx
      obtain ⟨i,hi⟩ := p _ hx
      simpa only [mul_inv_cancel_left] using (extendBy H g).mul_mem
        ((extendBy H g).zpow_mem (extension_mem _ _) i) (base_le H g hi)
    obtain ⟨Y,sub,e⟩ := prev.inside
    change gen Y = H at e
    rw [← eq,← e]
    rw [← e] at ih
    exact ih.cyclic sub hg (by rw [e]; exact norm m)

end Small

end BGT.Gap.Power
