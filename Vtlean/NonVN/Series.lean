import Vtlean.NonVN.WordBall

/-!
# Subnormal series and the short generating sets

The clauses are stated by elementary coset identities. This makes them
independent of quotient representatives and of computable equality.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {B B' : Finset G} {A K J : Subgroup G} {t : G}

/-- Representatives of every coset in K/A. -/
def Covered (B : Finset G) (A K : Subgroup G) : Prop :=
  ∀ y ∈ K, ∃ x ∈ B, x ∈ K ∧ x⁻¹ * y ∈ A

/-- The class of t generates K/A. We keep the actual lift in the ambient group. -/
def CyclicBy (A K : Subgroup G) (t : G) : Prop :=
  t ∈ K ∧ ∀ y ∈ K, ∃ n : ℤ, (t ^ n)⁻¹ * y ∈ A

structure Step (B : Finset G) (A K : Subgroup G) : Prop where
  le : A ≤ K
  normal : (A.subgroupOf K).Normal
  reps : Covered B A K ∨ ∃ t ∈ B, CyclicBy A K t

/-- Count only the infinite factors. In Mathlib, relative index zero means
infinite index. -/
def cost (A K : Subgroup G) : ℕ := if A.relIndex K = 0 then 1 else 0

/-- Finite subnormal series with specified representatives. The fourth
argument records the number of infinite factors, allowing repetitions. -/
inductive Series (B : Finset G) (A : Subgroup G) : Subgroup G → ℕ → Prop
  | refl : Series B A A 0
  | snoc {J K : Subgroup G} {q : ℕ} :
      Series B A J q → Step B J K → Series B A K (q + cost J K)

def Spans (B : Finset G) (A K : Subgroup G) : Prop := ∃ q, Series B A K q

def HasSeries (B : Finset G) : Prop := Spans B ⊥ ⊤

theorem Covered.finite (h : Covered B A K) : A.relIndex K ≠ 0 := by
  classical
  let D := {x : K // (x : G) ∈ B}
  let i : D → B := fun x => ⟨x.val.val, x.property⟩
  have hi : Function.Injective i := fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : B => (x : G)) e))
  have : Finite D := Finite.of_injective i hi
  let f : D → K ⧸ (A.subgroupOf K) := fun x => QuotientGroup.mk x.val
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z,hz,hzK,hd⟩ := h x x.property
    exact ⟨⟨⟨z,hzK⟩,hz⟩,QuotientGroup.eq.mpr hd⟩
  exact Subgroup.finiteIndex_iff.mp <|
    Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective f hf)

theorem Step.infinite (s : Step B A K) (h : A.relIndex K = 0) :
    ∃ t ∈ B, CyclicBy A K t := s.reps.resolve_left (fun c => c.finite h)

/-- In an infinite cyclic factor distinct nonnegative powers have distinct
cosets. Using this lemma for each final letter gives the product count. -/
theorem CyclicBy.powers (h : CyclicBy A K t) (hN : (A.subgroupOf K).Normal)
    (hinf : A.relIndex K = 0) {i j : ℕ} (heq : (t ^ i)⁻¹ * t ^ j ∈ A) : i = j := by
  let t' : K := ⟨t,h.1⟩
  let proj := QuotientGroup.mk' (A.subgroupOf K)
  have hnt : ¬ IsOfFinOrder (proj t') := by
    intro hfin
    have hsub : (Set.univ : Set (K ⧸ A.subgroupOf K)) ⊆ (Subgroup.zpowers (proj t') : Set _) := by
      intro q _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨n,hn⟩ := h.2 x x.property
      apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨n,?_⟩
      rw [← map_zpow]
      exact QuotientGroup.eq.mpr hn
    have hq : Finite (K ⧸ A.subgroupOf K) := Finite.of_finite_univ (hfin.finite_zpowers.subset hsub)
    exact (Subgroup.finiteIndex_iff.mp (Subgroup.finiteIndex_iff_finite_quotient.mpr hq)) hinf
  apply (injective_pow_iff_not_isOfFinOrder.mpr hnt)
  change proj t' ^ i = proj t' ^ j
  rw [← map_pow, ← map_pow]
  exact QuotientGroup.eq.mpr heq

theorem Step.mono (s : Step B A K) (h : B ⊆ B') : Step B' A K := by
  refine ⟨s.le, s.normal, ?_⟩
  rcases s.reps with c | ⟨t,ht,hs⟩
  · left
    intro y hy
    obtain ⟨x,hx,hk,ha⟩ := c y hy
    exact ⟨x,h hx,hk,ha⟩
  · exact .inr ⟨t,h ht,hs⟩

theorem Series.mono {q : ℕ} (s : Series B A K q) (h : B ⊆ B') : Series B' A K q := by
  induction s with
  | refl => exact .refl
  | snoc _ t ih => exact .snoc ih (t.mono h)

theorem Spans.mono (s : Spans B A K) (h : B ⊆ B') : Spans B' A K := by
  obtain ⟨q,s⟩ := s
  exact ⟨q,s.mono h⟩

theorem Spans.refl (B : Finset G) (A : Subgroup G) : Spans B A A := ⟨0,.refl⟩

theorem Spans.snoc (s : Spans B A J) (t : Step B J K) : Spans B A K :=
  s.elim (fun _ e => ⟨_, .snoc e t⟩)

theorem Spans.trans (s : Spans B A J) (t : Spans B J K) : Spans B A K := by
  obtain ⟨q,t⟩ := t
  induction t with
  | refl => exact s
  | snoc _ e ih => exact ih.snoc e

theorem full_series (h : ∀ x, x ∈ B) : HasSeries B := by
  refine Spans.snoc (Spans.refl _ _) ⟨bot_le, inferInstance, .inl ?_⟩
  exact fun y hy => ⟨y,h y,hy,by simp⟩

/-- The admissible short letters of a term. -/
def inside (B : Finset G) (K : Subgroup G) : Finset G := by
  classical
  exact B.filter fun g => g ∈ K

@[simp] theorem mem_inside {x : G} : x ∈ inside B K ↔ x ∈ B ∧ x ∈ K := by
  classical
  exact Finset.mem_filter

theorem inside_mono (h : A ≤ K) : inside B A ⊆ inside B K := by
  intro x hx
  exact mem_inside.mpr ⟨(mem_inside.mp hx).1,h (mem_inside.mp hx).2⟩

theorem Step.generates (s : Step B A K) (h : Subgroup.closure (inside B A : Set G) = A) :
    Subgroup.closure (inside B K : Set G) = K := by
  let L := Subgroup.closure (inside B K : Set G)
  have hA : A ≤ L := h.ge.trans (Subgroup.closure_mono (Finset.coe_subset.mpr (inside_mono s.le)))
  have mem (x : G) (hx : x ∈ B) (hK : x ∈ K) : x ∈ L :=
    Subgroup.subset_closure (mem_inside.mpr ⟨hx,hK⟩)
  refine le_antisymm ((Subgroup.closure_le _).mpr fun x hx => (mem_inside.mp hx).2) ?_
  intro y hy
  rcases s.reps with c | ⟨t,ht,htK,hd⟩
  · obtain ⟨x,hx,hK,ha⟩ := c y hy
    simpa using L.mul_mem (mem x hx hK) (hA ha)
  · obtain ⟨n,hn⟩ := hd y hy
    simpa using L.mul_mem (L.zpow_mem (mem t ht htK) n) (hA hn)

theorem Series.generates {q : ℕ} (s : Series B ⊥ K q) :
    Subgroup.closure (inside B K : Set G) = K := by
  induction s with
  | refl =>
    exact bot_unique ((Subgroup.closure_le _).mpr fun _ hx => (mem_inside.mp hx).2)
  | snoc _ e ih => exact e.generates ih

end Vtlean.NonVN
