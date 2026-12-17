/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Quotient
public import PowerGap.Baseline
public import Mathlib.GroupTheory.IsPerfect

/-! The growth alternative at real radii, in any universe. The exceptional
case records the exact derived term and its quotient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Subgroup
open scoped commutatorElement

universe u v
variable {G : Type u} [Group G] {F : Type v} [Group F] {R : ℝ} {d m n : ℕ}

structure PerfectTerm (G : Type u) [Group G] (d : ℕ) : Prop where
  fg : Group.FG (Subgroup.derivedSeries G d)
  perfect : Group.IsPerfect (Subgroup.derivedSeries G d)
  infinite : Infinite (Subgroup.derivedSeries G d)
  quotient : Group.IsVirtuallyNilpotent (G ⧸ Subgroup.derivedSeries G d)

theorem transfer_vn (e : F ≃* G) (h : Group.IsVirtuallyNilpotent F) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨N,nil,fi⟩ := h
  let p := e.toMonoidHom
  refine ⟨N.map p, Group.nilpotent_of_mulEquiv (N.equivMapOfInjective p e.injective), ?_⟩
  exact Subgroup.FiniteIndex.map_of_surjective N (show Function.Surjective p from e.surjective)

theorem PerfectTerm.transfer (e : F ≃* G) (h : PerfectTerm F d) : PerfectTerm G d := by
  let p := e.toMonoidHom
  have eq := Subgroup.map_derivedSeries_eq (show Function.Surjective p from e.surjective) d
  let a := (Subgroup.derivedSeries F d).equivMapOfInjective p e.injective
  have fg := h.fg
  have inf := h.infinite
  constructor
  · rw [← eq]
    exact Group.fg_of_surjective (f := a.toMonoidHom) a.surjective
  · rw [Subgroup.isPerfect_iff,← eq,← Subgroup.map_commutator,Subgroup.isPerfect_iff.mp h.perfect]
  · rw [← eq]
    exact Infinite.of_injective a a.injective
  exact transfer_vn (QuotientGroup.congr _ _ e eq) h.quotient

theorem log_budget (two : 2 ≤ n) :
    2 ≤ Nat.log 2 n + 1 ∧
      6400 * ((Nat.log 2 n:ℝ)+1)^22 ≤ 6^22*(log n)^22 := by
  have low := Nat.log_mono_right (b := 2) two
  rw [show Nat.log 2 2 = 1 by decide] at low
  refine ⟨by omega,?_⟩
  have pos : 0 < n := by omega
  have b : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 pos.ne'
  have logs := log_le_log (by positivity) b
  rw [log_pow] at logs
  have one : (1:ℝ) ≤ Nat.log 2 n := by exact_mod_cast low
  have half : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have bound : (Nat.log 2 n:ℝ) + 1 ≤ 4*log n := by
    linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (Nat.log 2 n))]
  calc
    _ ≤ 6400*(4*log n)^22 := by gcongr
    _ = (6400*4^22)*(log n)^22 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem term_from_ball (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (two : 2 ≤ m) (room : 6400*m^22 ≤ ⌊R⌋₊) (cap : (ball A R).card < 2^m) :
    PerfectTerm G (terminalDepth m) := by
  classical
  let S := marking A
  have one := mark_unit A
  have symm := mark_inv A
  have gt0 := mark_gen A top
  let := countable_marking S one symm gt0
  let F := Shrink.{0} G
  let e : F ≃* G := Shrink.mulEquiv
  let q := e.symm.toMonoidHom
  let T := S.image q
  have ot : 1 ∈ T := mem_image.mpr ⟨1,one,map_one q⟩
  have it (x : F) (hx : x ∈ T) : x⁻¹ ∈ T := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,symm _ hy,map_inv q _⟩
  have gt : Subgroup.closure (T : Set F) = ⊤ := by
    rw [show (T : Set F) = q '' (S : Set G) by simp [T], ← MonoidHom.map_closure]
    change Subgroup.closure (S:Set G) = ⊤ at gt0
    rw [gt0, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr (show Function.Surjective q from e.symm.surjective)]
  have ct : (T^⌊R⌋₊).card < 2^m := by
    unfold T
    rw [← image_pow,card_image_of_injective _ (show Function.Injective q from e.symm.injective)]
    exact cap
  have h := perfect_quotient (S := T) ⟨ot,it⟩ gt two room ct
  obtain ⟨perfect,fg,vn,small⟩ := h
  apply PerfectTerm.transfer e
  exact ⟨fg,Subgroup.isPerfect_iff.mpr perfect,
    not_finite_iff_infinite.mp (fun fin => nv (transfer_vn e (small fin))),vn⟩

/-- This unconditional alternative fixes the exceptional depth using the
actual ball size. It does not assert the first alternative in all groups. -/
theorem growth_or_perfect (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (big : 1 ≤ R) :
    R < 6^22*(log ((ball A R).card:ℝ))^22 ∨
      PerfectTerm G (terminalDepth (Nat.log 2 (ball A R).card + 1)) := by
  by_cases small : R < 6^22*(log ((ball A R).card:ℝ))^22
  · exact .inl small
  obtain ⟨two,le⟩ := log_budget (size_at_least_two A top nv big)
  apply Or.inr
  refine term_from_ball A top nv two ?_ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  apply Nat.le_floor
  push_cast
  exact le.trans (le_of_not_gt small)

end BGT.Gap.Power
