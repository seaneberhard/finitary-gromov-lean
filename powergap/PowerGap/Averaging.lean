/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeightedWords

/-! One finite probability law on short words for simultaneous comparison of bounded nonnegative tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset (Mark E)} {q l : ℕ} {ε ρ B : ℝ} {F G : Rot E → ℝ}

theorem compare_step (p : 0 ≤ ε) (X : Rot E) (fp : ∀ U, 0 ≤ F U) (bound : ∀ U, F U ≤ B) :
    ∑ i ∈ s, weight q ε i * F (X*i.2) ≤
      (1+ε)*(∑ i ∈ s with i.1 < q, weight q ε (push X i)*F (X*i.2)) +
        ε*s.card*B := by
  rw [sum_filter,Finset.mul_sum,show ε*s.card*B = ∑ _i ∈ s, ε*B by simp; ring,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := mul_le_mul_of_nonneg_left (bound (X*x.2)) p
  split
  next a =>
    rw [weight_step X x a,add_mul,mul_assoc]
    exact add_le_add le_rfl h
  next a =>
    have b := le_of_not_gt a
    rw [weight_end x b,zero_mul,mul_zero,zero_add]
    exact mul_nonneg p ((fp 1).trans (bound 1))

variable [DecidableEq (Rot E)] {A : Finset (Rot E)} {X : Rot E}

theorem weighted_comparison (h : Optimal s (marks A q) mdist ρ (weight q ε))
    (p : 0 ≤ ε) (rp : 0 ≤ ρ) (x : X ∈ A)
    (fp : ∀ U, 0 ≤ F U) (b : ∀ U, F U ≤ B) (gp : ∀ U, 0 ≤ G U)
    (test : ∀ U V, ‖op U-op V‖ ≤ ρ → F U ≤ G V) :
    ∑ i ∈ s, weight q ε i * F (X*i.2) ≤
      (1+ε)*(∑ i ∈ s, weight q ε i * G i.2) + ε*s.card*B := by
  refine (compare_step p X fp b).trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact h.test (filter_subset (fun i => i.1 < q) _)
    (fun _ _ => norm_sub_rev _ _) (fun i => by simpa [mdist] using rp)
    (fun _ _ => weight_nonneg p _) (push X) (push_injective X)
    (fun _ hi => push_mem x (h.sub (mem_filter.mp hi).1) (mem_filter.mp hi).2)
    (push_isometry X) (F := fun i => F (X*i.2)) (G := fun i => G i.2)
    (fun _ _ => fp _) (fun _ _ => gp _) (fun _ _ _ _ => test _ _)

end BGT.Gap.Power.Rotations
