/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SymLaw

/-! The same reversible law works for all product tests of degree up to the order selected for this block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule
set_option exponentiation.threshold 25000000

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K : E →L[ℝ] E} {Q : Submodule ℝ E} {V : Rot E} {law : Law E}
  {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {s : Finset A} {U : A → Rot E}

structure Design (ν : Law E) (Q : Submodule ℝ E) (q t i h : ℕ) (s : Finset A)
    (U : A → Rot E) (J K : E →L[ℝ] E) [FiniteDimensional ℝ E] : Prop where
  rank : finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E))
  short : ν.Short (relatives s U) (2*q)
  length : q ≤ 2^(t^1899963)
  error : q*blockTrack t i h ≤ (tower t 1164925)⁻¹
  sym : Reversible ν
  moments : MomentLaw ν t Q J K
  stable : Fixed (relatives s U) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 1164975)

variable [FiniteDimensional ℝ E] {q : ℕ}

theorem design [Finite A] (a : Ready big i h s U J K) :
    ∃ Q ν q, Design ν Q q t i h s U J K := by
  obtain ⟨Q,ν,q,rk,m,len,e,u,fixed⟩ := short_design a
  exact ⟨Q,symLaw ν,q,rk,sym_short (relatives_inv _ _) m,len,e,reversible_sym _,u.sym,fixed⟩

theorem Design.right (d : Design law Q q t i h s U J K) (v : Admissible Q J K V)
    {I : Type} [Fintype I] (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (z w : I → E) (n : ∀ i, ‖z i‖ ≤ 1) (m : ∀ i, ‖w i‖ ≤ 1) :
    |law.mean (fun Y => testProd z w Y⁻¹) - law.mean (fun Y => testProd z w (V*Y⁻¹))| ≤
      (tower t 1164810)⁻¹ := by
  rw [d.sym (testProd z w),d.sym (fun U => testProd z w (V*U))]
  exact d.moments V v ord z w n m

theorem Design.left (d : Design law Q q t i h s U J K)
    {I : Type} [Fintype I] (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (z w : I → E) (n : ∀ i, ‖z i‖ ≤ 1) (m : ∀ i, ‖w i‖ ≤ 1)
    (v : Admissible Q J K V) :
    |law.mean (testProd z w) - law.mean (fun Y => testProd z w (V*Y))| ≤ (tower t 1164810)⁻¹ :=
  d.moments V v ord z w n m

end Sketch
end BGT.Gap.Power.Rotations
