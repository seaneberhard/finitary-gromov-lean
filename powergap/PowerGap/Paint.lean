/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignAverage

/-! Select blocks of slots of one color. Their indicators have nonnegative covariance and are independent on disjoint blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {J : Type} [Fintype J] [DecidableEq J]
  {s t : Finset J} {h : ℕ}

def painted (s : Finset J) (a : Fin 5) (f : J → Fin 5) : ℝ :=
  if ∀ i ∈ s, f i = a then 1 else 0

def paintMean (k : ℕ) : ℝ := (1/5:ℝ)^k

theorem paint_union (a : Fin 5) (f : J → Fin 5) :
    painted s a f * painted t a f = painted (s ∪ t) a f := by
  have eq : (∀ i ∈ s ∪ t, f i = a) ↔ (∀ i ∈ s, f i = a) ∧ (∀ i ∈ t, f i = a) := by
    simp only [mem_union]; grind
  simp only [painted,eq]
  split <;> split <;> simp_all

theorem paint_as_prod (a : Fin 5) (f : J → Fin 5) :
    painted s a f = ∏ i, if i ∈ s then (if f i = a then (1:ℝ) else 0) else 1 := by
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  by_cases z : ∀ i ∈ s, f i = a
  · rw [painted,ite_eq_left z]
    exact (prod_eq_one (fun i hi => ite_eq_left (z i hi))).symm
  rw [painted,ite_eq_right z]
  push Not at z
  obtain ⟨i,h,e⟩ := z
  exact (prod_eq_zero h (ite_eq_right e)).symm

theorem paint_mean (s : Finset J) (a : Fin 5) :
    univ.expect (painted s a) = paintMean s.card := by
  have eq (i : J) : (univ.expect fun z : Fin 5 =>
      if i ∈ s then (if z = a then (1:ℝ) else 0) else 1) =
      if i ∈ s then (1/5:ℝ) else 1 := by
    by_cases p : i ∈ s
    · simp [p]
    simp [p]
  rw [show painted s a = fun f => _ from funext (paint_as_prod (s := s) a),
    mean_prod (fun i z => if i ∈ s then (if z = a then (1:ℝ) else 0) else 1)]
  simp_rw [eq]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,paintMean]

def paintCov (s t : Finset J) : ℝ := paintMean (s ∪ t).card-paintMean s.card*paintMean t.card

omit [Fintype J] in
theorem paint_bounds (s t : Finset J) : 0 ≤ paintCov s t ∧ paintCov s t ≤ 1 := by
  unfold paintCov paintMean
  constructor
  · rw [sub_nonneg,← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_union_le _ _)
  exact (sub_le_self _ (by positivity)).trans (pow_le_one₀ (by norm_num) (by norm_num))

omit [Fintype J] in
theorem paint_zero (p : Disjoint s t) : paintCov s t = 0 := by
  rw [paintCov,card_union_of_disjoint p,paintMean,paintMean,paintMean,pow_add,sub_self]

end Sketch
end BGT.Gap.Power.Rotations
