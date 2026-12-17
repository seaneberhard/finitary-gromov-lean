/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Witness
public import PowerGap.Transfer

/-! One structural statement for arbitrary finitely generated groups and
nonabelian simple groups. All constants precede the group quantifier. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {R v : ℝ} {r L : ℕ}

open Classical in
/-- A symmetric marking in a small model, with all its word balls. -/
theorem small_model (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤) :
    ∃ (F : Type) (_ : Group F) (e : F ≃* G) (T : Finset F), Alphabet T ∧
      gen T = ⊤ ∧ ∀ r : ℕ, (T^r).image e = ball A r := by
  classical
  let S := marking A
  let := countable_marking S (mark_unit A) (mark_inv A) (mark_gen A top)
  let F := Shrink.{0} G
  let e : F ≃* G := Shrink.mulEquiv
  let q := e.symm.toMonoidHom
  let T := S.image q
  have ot : 1 ∈ T := mem_image.mpr ⟨1,mark_unit A,map_one q⟩
  have it (x : F) (hx : x ∈ T) : x⁻¹ ∈ T := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,mark_inv A _ hy,map_inv q _⟩
  have gt : Subgroup.closure (T : Set F) = ⊤ := by
    rw [show (T : Set F) = q '' (S : Set G) by simp [T], ← MonoidHom.map_closure]
    rw [show Subgroup.closure (S:Set G) = ⊤ from mark_gen A top,
      ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr
        (show Function.Surjective q from e.symm.surjective)]
  refine ⟨F,inferInstance,e,T,⟨ot,it⟩,gt,?_⟩
  intro j
  change (T^j).image e.toMonoidHom = _
  rw [image_pow,show T.image e.toMonoidHom = S by
    simp [T,q,image_image,Function.comp_def]]
  simp [S,ball]

/-- At integer radius r with log-volume cap v the witnesses all fit at L. -/
def Common (r L : ℕ) (v : ℝ) : Prop :=
  ∀ (F : Type) [Group F] [DecidableEq F] (S : Finset F), Alphabet S → gen S = ⊤ →
    ((S^r).card:ℝ) ≤ exp v → SeriesAt (S^L) ⊤

theorem Common.series (test : Common ⌊R⌋₊ L v) (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤)
    (cap : ((ball A R).card:ℝ) ≤ exp v) : SeriesAt (ball A L) ⊤ := by
  classical
  obtain ⟨F,inst,e,T,s,t,b⟩ := small_model A top
  have eq : (T^⌊R⌋₊).image e = ball A R := by
    rw [b]
    simp [ball]
  have size : (T^⌊R⌋₊).card = (ball A R).card := by
    rw [← eq,card_image_of_injective _ e.injective]
  have h := (test F T s t (by rw [size]; exact cap)).map e.toMonoidHom
  rw [← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr
    (show Function.Surjective e.toMonoidHom from e.surjective)] at h
  rwa [← b]

theorem Common.virtual (test : Common ⌊R⌋₊ L v) (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤)
    (cap : ((ball A R).card:ℝ) ≤ exp v) (lo : 2 ≤ L)
    (room : 50*(⌊2*v⌋₊+1)^3*L ≤ ⌊R⌋₊) : Group.IsVirtuallyNilpotent G := by
  classical
  obtain ⟨F,inst,e,T,s,t,b⟩ := small_model A top
  have eq : (T^⌊R⌋₊).image e = ball A R := by
    rw [b]
    simp [ball]
  have size : (T^⌊R⌋₊).card = (ball A R).card := by
    rw [← eq,card_image_of_injective _ e.injective]
  have ct : ((T^⌊R⌋₊).card:ℝ) ≤ exp v := by rw [size]; exact cap
  have sh := short_of_series (test F T s t ct) (one_mem_pow s.unit)
  have below : (T^⌊R⌋₊).card < 2^(⌊2*v⌋₊+1) := Nat.cast_lt.mp (ct.trans_lt (count_cap v))
  have one : 1 ≤ T.card := card_pos.mpr ⟨_,s.unit⟩
  obtain ⟨N,fi,nil⟩ := ascent_generated sh s lo (Nat.succ_pos _) room
    (below.trans_le (Nat.le_mul_of_pos_right _ one))
  refine ⟨N.map e.toMonoidHom, Group.nilpotent_of_mulEquiv
    (N.equivMapOfInjective e.toMonoidHom e.injective),?_⟩
  exact Subgroup.FiniteIndex.map_of_surjective N
    (show Function.Surjective e.toMonoidHom from e.surjective)

theorem Common.simple [IsSimpleGroup G] (test : Common ⌊R⌋₊ L v) (A : Finset G)
    (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G)
    (cap : ((ball A R).card:ℝ) ≤ exp v) : ∀ x : G, x ∈ ball A L :=
  (test.series A top cap).simple na rfl

end BGT.Gap.Power
