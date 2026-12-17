/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FlatPair

/-! Finite product means and the elementary contractions for independent signs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped BigOperators

variable {I Ω : Type} [Fintype I] [DecidableEq I]

theorem mean_prod [Fintype Ω] (f : I → Ω → ℝ) :
    (univ.expect fun u : I → Ω => ∏ i, f i (u i)) =
      ∏ i, univ.expect (f i) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.prod_sum f]

omit [DecidableEq I] in
theorem mean_witness [Nonempty I] (f : I → ℝ) :
    ∃ i, f i ≤ univ.expect f := by
  have p : ∑ i, f i ≤ ∑ _i : I, univ.expect f := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_mul_expect]
  obtain ⟨i,_,a⟩ := exists_le_of_sum_le univ_nonempty p
  exact ⟨i,a⟩

def signAt (u : I → Bool) (i : I) : ℝ := if u i then 1 else -1

omit [DecidableEq I] [Fintype I] in
@[simp] theorem sign_sq (u : I → Bool) (i : I) : signAt u i * signAt u i = 1 := by
  unfold signAt
  split <;> simp

def flipAt (i : I) : (I → Bool) ≃ (I → Bool) :=
  let f := fun u : I → Bool => fun j => if i = j then !(u j) else u j
  have h : Function.Involutive f := by
    intro u
    funext j
    simp only [f]
    split <;> simp
  ⟨f,f,h,h⟩

omit [Fintype I] in
theorem flipAt_apply (u : I → Bool) (i j : I) :
    flipAt i u j = if i = j then !(u j) else u j := rfl

omit [Fintype I] in
@[simp] theorem sign_flip (u : I → Bool) (i : I) :
    signAt (flipAt i u) i = -signAt u i := by
  cases e : u i <;> simp [signAt,flipAt_apply,e]

omit [Fintype I] in
theorem sign_stay (u : I → Bool) {i j : I} (h : i ≠ j) :
    signAt (flipAt i u) j = signAt u j := by simp [signAt,flipAt_apply,h]

theorem mean_odd (i : I) (f : (I → Bool) → ℝ)
    (odd : ∀ u, f (flipAt i u) = -f u) : univ.expect f = 0 := by
  have p := Fintype.expect_equiv (flipAt i) (fun u => -f u) f (fun u => (odd u).symm)
  rw [expect_neg_distrib] at p
  linarith only [p]

theorem mean_sign {i j : I} (h : i ≠ j) :
    (univ.expect fun u : I → Bool => signAt u i * signAt u j) = 0 := by
  apply mean_odd i
  intro u
  rw [sign_flip,sign_stay _ h,neg_mul]

theorem fourth {i j k l : I} (ij : i ≠ j) (kl : k ≠ l) :
    (univ.expect fun u : I → Bool =>
      signAt u i * signAt u j * (signAt u k * signAt u l)) =
      (if i = k ∧ j = l then (1:ℝ) else 0)+(if i = l ∧ j = k then 1 else 0) := by
  by_cases a : i = k
  · subst k
    simp only [kl,true_and,false_and,
      ite_false,add_zero, mul_mul_mul_comm (signAt _ i) _ (signAt _ i),sign_sq,one_mul]
    by_cases b : j = l
    · subst l
      simp
    rw [ite_eq_right b,mean_sign b]
  by_cases b : i = l
  · subst l
    simp only [a,true_and,false_and,
      ite_false,zero_add, mul_comm (signAt _ k) (signAt _ i),
      mul_mul_mul_comm (signAt _ i) _ (signAt _ i),sign_sq,one_mul]
    by_cases c : j = k
    · subst k
      simp
    rw [ite_eq_right c,mean_sign c]
  simp only [a,b,false_and,ite_false,add_zero]
  apply mean_odd i
  intro u
  rw [sign_flip,sign_stay _ ij,sign_stay _ a,sign_stay _ b,neg_mul,neg_mul]

end Sketch
end BGT.Gap.Power.Rotations
