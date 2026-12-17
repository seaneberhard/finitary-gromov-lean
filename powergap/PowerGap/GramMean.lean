/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignAverage

/-! The Gram matrix of a list of independent sign vectors, scaled by the square root of the list size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {D M : Type} [Fintype M] [Nonempty M] [DecidableEq D]

abbrev Table (M D : Type) := M × D → Bool

def diag (a b : D) : ℝ := if a = b then 1 else 0

def gram (u : Table M D) (a b : D) : ℝ :=
  (∑ j, signAt u (j,a) * signAt u (j,b)) / Fintype.card M

@[simp] theorem diag_self (a : D) : diag a a = 1 := by simp [diag]

omit [DecidableEq D] in
@[simp] theorem gram_self (u : Table M D) (a : D) : gram u a a = 1 := by
  simp [gram]

variable [DecidableEq M] [Fintype D]

theorem mean_gram (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (a b : D) :
    (univ.expect fun u : Table M D => gram u a b) = diag a b := by
  by_cases e : a = b
  · subst b
    simp
  unfold gram
  rw [← expect_div,expect_sum_comm]
  have h (j : M) : (j,a) ≠ (j,b) := by simp [e]
  simp [mean_sign (h _),diag,e]

def cov (M : Type) [Fintype M] [DecidableEq M] (a b c d : D) : ℝ :=
  (univ.expect fun u : Table M D => gram u a b * gram u c d) - diag a b * diag c d

theorem cov_symm (M : Type) [Fintype M] [DecidableEq M] (a b c d : D) :
    cov M a b c d = cov M c d a b := by
  simp only [cov,mul_comm (gram _ a b),mul_comm (diag a b)]

theorem cov_diag (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b c : D) :
    cov M a a b c = 0 := by simp [cov,mean_gram]

theorem cov_off (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {a b c d : D}
    (ab : a ≠ b) (cd : c ≠ d) :
    cov M a b c d = (diag (a,b) (c,d) + diag (a,b) (d,c)) / (Fintype.card M : ℝ) := by
  have h (j k : M) :
      (univ.expect fun u : Table M D =>
        signAt u (j,a)*signAt u (j,b)*(signAt u (k,c)*signAt u (k,d))) =
      if j = k then diag (a,b) (c,d) + diag (a,b) (d,c) else 0 := by
    rw [fourth (by simp [ab]) (by simp [cd])]
    by_cases e : j = k <;> simp [e,diag]
  unfold cov gram
  rw [show diag a b = 0 by simp [diag,ab],zero_mul,sub_zero]
  simp only [div_mul_div_comm,← expect_div,sum_mul,mul_sum,expect_sum_comm,h]
  simp [nsmul_eq_mul]
  field_simp

theorem cov_row (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {a b : D}
    (ab : a ≠ b) (c d : D) :
    cov M a b c d = (diag (a,b) (c,d) + diag (b,a) (c,d)) / (Fintype.card M : ℝ) := by
  by_cases cd : c = d
  · subst c
    rw [cov_symm,cov_diag]
    by_cases e : a = d
    · subst d
      simp [diag,ab.symm]
    simp [diag,e]
  rw [cov_off M ab cd]
  simp only [diag,Prod.mk.injEq,and_comm]

theorem cov_nonneg (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b c d : D) :
    0 ≤ cov M a b c d := by
  by_cases h : a = b
  · subst b
    rw [cov_diag]
  rw [cov_row M h]
  unfold diag
  split_ifs <;> positivity

theorem cov_sum (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b : D) :
    ∑ c, ∑ d, cov M a b c d ≤ 2 / (Fintype.card M : ℝ) := by
  by_cases h : a = b
  · subst b
    simp [cov_diag]
    positivity
  simp only [cov_row M h, ← sum_div, sum_add_distrib, ← Fintype.sum_prod_type (diag (a,b)),
    ← Fintype.sum_prod_type (diag (b,a))]
  simp [diag,one_add_one_eq_two]

end Sketch
end BGT.Gap.Power.Rotations
