/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignAverage

/-! Compute the first and second moments of individual color indicators for seven colors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {J : Type} [Fintype J] [DecidableEq J]
  {s t : Finset J} {h : ℕ}

def coloredSeven (s : Finset J) (a : Fin 7) (f : J → Fin 7) : ℝ :=
  if ∀ i ∈ s, f i = a then 1 else 0

def seventhMean (k : ℕ) : ℝ := (1/7:ℝ)^k

theorem seven_union (a : Fin 7) (f : J → Fin 7) :
    coloredSeven s a f * coloredSeven t a f = coloredSeven (s ∪ t) a f := by
  have eq : (∀ i ∈ s ∪ t, f i = a) ↔ (∀ i ∈ s, f i = a) ∧ (∀ i ∈ t, f i = a) := by
    simp only [mem_union]; grind
  simp only [coloredSeven,eq]
  split <;> split <;> simp_all

theorem seven_as_prod (a : Fin 7) (f : J → Fin 7) :
    coloredSeven s a f = ∏ i, if i ∈ s then (if f i = a then (1:ℝ) else 0) else 1 := by
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  by_cases z : ∀ i ∈ s, f i = a
  · rw [coloredSeven,ite_eq_left z]
    exact (prod_eq_one (fun i hi => ite_eq_left (z i hi))).symm
  rw [coloredSeven,ite_eq_right z]
  push Not at z
  obtain ⟨i,h,e⟩ := z
  exact (prod_eq_zero h (ite_eq_right e)).symm

theorem seven_mean (s : Finset J) (a : Fin 7) :
    univ.expect (coloredSeven s a) = seventhMean s.card := by
  have eq (i : J) : (univ.expect fun z : Fin 7 =>
      if i ∈ s then (if z = a then (1:ℝ) else 0) else 1) =
      if i ∈ s then (1/7:ℝ) else 1 := by
    by_cases p : i ∈ s
    · simp [p]
    simp [p]
  rw [show coloredSeven s a = fun f => _ from funext (seven_as_prod (s := s) a),
    mean_prod (fun i z => if i ∈ s then (if z = a then (1:ℝ) else 0) else 1)]
  simp_rw [eq]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,seventhMean]

def sevenCov (s t : Finset J) : ℝ :=
  seventhMean (s ∪ t).card-seventhMean s.card*seventhMean t.card

theorem seven_product (s t : Finset J) (a : Fin 7) :
    (univ.expect fun f =>
      (coloredSeven s a f-seventhMean s.card)*(coloredSeven t a f-seventhMean t.card)) = sevenCov s t := by
  simp only [sub_mul,mul_sub,seven_union,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,seven_mean,sevenCov]
  ring

theorem seven_cross (i j : J) (a : Fin 7) :
    (univ.expect fun f : J → Fin 7 =>
      ((if f i = a then (1:ℝ) else 0)-1/7)*((if f j = a then (1:ℝ) else 0)-1/7)) =
        if i = j then 6/49 else 0 := by
  have m := seven_product ({i} : Finset J) {j} a
  have eq (f : J → Fin 7) (i : J) : (∀ j ∈ ({i} : Finset J), f j = a) ↔ f i = a := by simp
  simp only [sevenCov,seventhMean,coloredSeven,eq,card_singleton,pow_one] at m
  rw [m]
  by_cases e : i = j
  · subst j
    norm_num
  rw [card_union_of_disjoint (disjoint_singleton.mpr e),card_singleton,card_singleton,ite_eq_right e]
  norm_num

end Sketch
end BGT.Gap.Power.Rotations
