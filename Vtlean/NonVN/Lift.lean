import Vtlean.NonVN.Series
import Vtlean.NonVN.Transport

/-!
# Lifting the representatives

Both kinds of factor survive projection and full inverse image. In
particular the quotient lift uses literal lifting of words, with no
quasi-isometry constant.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {B : Finset G} {B' : Finset H} {A K : Subgroup G}
  {A' K' : Subgroup H}

theorem Step.map (s : Step B A K) (f : G →* H) (hB : ∀ x ∈ B, f x ∈ B') :
    Step B' (A.map f) (K.map f) := by
  have h : A.map f ≤ K.map f := Subgroup.map_mono s.le
  refine ⟨h,(Subgroup.normal_subgroupOf_iff h).mpr ?_,?_⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨x,hx,rfl⟩
    exact ⟨x*a*x⁻¹,(Subgroup.normal_subgroupOf_iff s.le).mp s.normal a x ha hx, by simp⟩
  · rcases s.reps with c | ⟨t,ht,htK,hcy⟩
    · left
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,hk,ha⟩ := c y hy
      exact ⟨f x,hB x hx,⟨x,hk,rfl⟩,x⁻¹*y,ha,by simp⟩
    · right
      refine ⟨f t,hB _ ht,⟨t,htK,rfl⟩,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨n,hn⟩ := hcy y hy
      exact ⟨n,(t^n)⁻¹*y,hn,by simp⟩

theorem Spans.map (s : Spans B A K) (f : G →* H) (hB : ∀ x ∈ B, f x ∈ B') :
    Spans B' (A.map f) (K.map f) := by
  obtain ⟨q,s⟩ := s
  induction s with
  | refl => exact Spans.refl _ _
  | snoc _ t ih => exact ih.snoc (t.map f hB)

theorem Step.comap (s : Step B' A' K') (f : G →* H)
    (hB : ∀ x ∈ B', ∃ y ∈ B, f y = x) :
    Step B (A'.comap f) (K'.comap f) := by
  have h : A'.comap f ≤ K'.comap f := Subgroup.comap_mono s.le
  refine ⟨h,(Subgroup.normal_subgroupOf_iff h).mpr ?_,?_⟩
  · intro a x ha hx
    change f (x * a * x⁻¹) ∈ A'
    simpa only [map_mul,map_inv] using
      (Subgroup.normal_subgroupOf_iff s.le).mp s.normal (f a) (f x) ha hx
  · rcases s.reps with c | ⟨t,ht,htK,hcy⟩
    · left
      intro y hy
      obtain ⟨x,hx,hk,ha⟩ := c (f y) hy
      obtain ⟨z,hz,rfl⟩ := hB x hx
      refine ⟨z,hz,hk,?_⟩
      change f (z⁻¹ * y) ∈ A'
      simpa only [map_mul,map_inv] using ha
    · right
      obtain ⟨z,hz,rfl⟩ := hB t ht
      refine ⟨z,hz,htK,?_⟩
      intro y hy
      obtain ⟨n,hn⟩ := hcy (f y) hy
      refine ⟨n,?_⟩
      change f ((z^n)⁻¹ * y) ∈ A'
      simpa only [map_mul,map_inv,map_zpow] using hn

theorem Spans.comap (s : Spans B' A' K') (f : G →* H)
    (hB : ∀ x ∈ B', ∃ y ∈ B, f y = x) :
    Spans B (A'.comap f) (K'.comap f) := by
  obtain ⟨q,s⟩ := s
  induction s with
  | refl => exact Spans.refl _ _
  | snoc _ t ih => exact ih.snoc (t.comap f hB)

theorem quotient_lift (N : Subgroup G) [N.Normal] (S : Finset G) (w : ℝ)
    (h : HasSeries (ball (markImage (QuotientGroup.mk' N) S) w)) :
    Spans (ball S w) N ⊤ := by
  have s := Spans.comap (B := ball S w) h (QuotientGroup.mk' N)
    (fun x hx => (mem_map_ball _ x).mp hx)
  change Spans (ball S w) (QuotientGroup.mk' N).ker ⊤ at s
  rwa [QuotientGroup.ker_mk'] at s

theorem subgroup_lift (K : Subgroup G) (S : Finset G) (T : Finset K)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hT : ∀ x ∈ T, (x : G) ∈ ball S M) (h : HasSeries (ball T R)) :
    Spans (ball S (M * R)) ⊥ K := by
  have s := Spans.map (B' := ball S (M * R)) h K.subtype
    (fun _ hx => transport K.subtype hM hR hT hx)
  have hK : (⊤ : Subgroup K).map K.subtype = K := by
    ext x
    exact ⟨fun ⟨y,_,hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x,hx⟩,trivial,rfl⟩⟩
  rwa [Subgroup.map_bot,hK] at s

end Vtlean.NonVN
