/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramOverlap

/-! Add the diagonal and off-diagonal terms for a family of pair insertions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

omit [Fintype I] in
theorem off_diagonal (s : Finset I) (f : I → ℝ) (v : I → I → ℝ)
    (pr : 0 ≤ r) (fp : ∀ j, 0 ≤ f j)
    (diag : ∀ j ∈ s, v j j ≤ u*f j)
    (diff : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 2*v j k ≤ r*(f j+f k)) :
    ∑ j ∈ s, ∑ k ∈ s, v j k ≤ (u+s.card*r)*∑ j ∈ s, f j := by
  have b (j) (hj : j ∈ s) (k) (hk : k ∈ s) :
      2*v j k ≤ (if k = j then 2*u*f j else 0) + r*(f j+f k) := by
    split
    next h =>
      subst k
      apply le_add_of_le_of_nonneg _ (mul_nonneg pr (add_nonneg (fp _) (fp _)))
      linarith only [diag j hj]
    next h =>
      rw [zero_add]
      exact diff j hj k hk (Ne.symm h)
  have z (j) (hj : j ∈ s) :
      2*(∑ k ∈ s,v j k) ≤ 2*u*f j + r*(s.card*f j+∑ k ∈ s, f k) := by
    simpa only [← mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_left hj,sum_const,nsmul_eq_mul]
      using sum_le_sum (b j hj)
  have m := sum_le_sum z
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at m
  linarith only [m]

theorem term_sum [Nonempty D] {s : Finset I} (out : i ∉ s)
    (M : D → D → ℝ) (rp : 0 ≤ r) (price : area M ≤ u)
    (cost : ∀ x : D → ℝ, energy (fun i => ∑ j, M i j*x j) ≤ r*energy x)
    (V : I → (I → D) → ℝ) (ig : ∀ j ∈ s, Ignores i (V j) ∧ Ignores j (V j)) :
    (Fintype.card D:ℝ)^2 * energy (fun x => ∑ j ∈ s, term M i j (V j) x) ≤
      (u+s.card*r)*∑ j ∈ s, energy (V j) := by
  have ne (j) (hj : j ∈ s) : i ≠ j := fun h => out (h.symm ▸ hj)
  let v := fun j k => (Fintype.card D:ℝ)^2 *
    ∑ x, term M i j (V j) x * term M i k (V k) x
  have b (j) (hj : j ∈ s) : v j j ≤ u*energy (V j) := by
    have a := term_self (ne j hj) (ig j hj).1 (ig j hj).2 M
    simp only [v,← sq]
    exact a.trans_le (mul_le_mul_of_nonneg_right price (ep _))
  refine le_trans ?_ (off_diagonal s _ v rp (fun _ => ep _) b
    (fun j hj k hk z => term_cross (ne j hj) (ne k hk) z
      (ig j hj).1 (ig j hj).2 (ig k hk).1 (ig k hk).2 M cost))
  simp only [v,← mul_sum]
  simp only [energy,sq,sum_mul_sum]
  rw [sum_comm]
  exact le_of_eq (congrArg (fun x : ℝ => ((Fintype.card D:ℝ)*Fintype.card D)*x)
    (sum_congr rfl (fun _ _ => sum_comm)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
