/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LinearCode

/-! A rank estimate for the product of an ordinary spherical code kernel and an auxiliary Gram kernel. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

variable [Fintype α] [Fintype β]

def wedgePowers (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (x : E) (y : F) (a : Sym α k × (Fin m → β)) : ℝ :=
  powers b x a.1 * ∏ j, ⟪y,c (a.2 j)⟫

theorem wedgePowers_dot (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (x z : E) (y w : F) (k m : ℕ) :
    ∑ a : Sym α k × (Fin m → β), wedgePowers b c x y a*wedgePowers b c z w a =
      ⟪x,z⟫^k * ⟪y,w⟫^m := by
  have aux : ∑ j : Fin m → β, (∏ i, ⟪y,c (j i)⟫)*(∏ i, ⟪w,c (j i)⟫) = ⟪y,w⟫^m := by
    have h := Fintype.prod_sum (ι := Fin m) (κ := fun _ => β)
      (fun _ i => ⟪y,c i⟫*⟪w,c i⟫)
    simp only [prod_mul_distrib] at h
    rw [← h,prod_const,card_univ,Fintype.card_fin]
    congr 1
    rw [← c.sum_inner_mul_inner y w]
    exact sum_congr rfl fun i _ => congrArg (fun z => ⟪y,c i⟫*z) (real_inner_comm _ _)
  rw [Fintype.sum_prod_type,← powers_dot b,← aux,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem joint_gram_rank (b : OrthonormalBasis α ℝ E) (c : OrthonormalBasis β ℝ F)
    (f : I → E) (g : I → F) (k m : ℕ)
    (p : ∀ i ∈ s, ‖f i‖ = 1) (q : ∀ i ∈ s, ‖g i‖ = 1) :
    (s.card:ℝ)^2 ≤ ((Fintype.card α+k-1).choose k * (Fintype.card β:ℝ)^m) *
      ∑ i ∈ s, ∑ j ∈ s, (⟪f i,f j⟫^2)^k * (⟪g i,g j⟫^2)^m := by
  have r := gram_rank (fun i => (wedgePowers b c (f i) (g i) : Sym α k × (Fin m → β) → ℝ)) s (by
    intro i hi
    rw [wedgePowers_dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,p i hi,q i hi]
    simp)
  simp only [wedgePowers_dot,Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul,mul_comm k 2,mul_comm m 2] at r ⊢
  exact r

theorem gram_count (s : Finset I) (f : I → I → ℝ) (D : ℕ) (c : ℝ)
    (p : ∀ i ∈ s, f i i = 1) (q : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j ≤ c)
    (bound : (s.card:ℝ)^2 ≤ D*∑ i ∈ s, ∑ j ∈ s, f i j)
    (small : 2*D*c ≤ 1) (pos : 0 ≤ c) :
    s.card ≤ 2*D := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  have r : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ (s.card:ℝ)^2*c+s.card := by
    refine le_trans (b := ∑ _ ∈ s, ((s.card:ℝ)*c+1)) (sum_le_sum ?_) ?_
    · intro i hi
      have e : ∑ j ∈ s, (c + if i = j then (1:ℝ) else 0) = (s.card:ℝ)*c+1 := by
        simp [sum_add_distrib,hi]
      rw [← e]
      apply sum_le_sum
      intro j hj
      by_cases h : i = j
      · subst j
        simpa [p i hi] using pos
      simp [h,q i hi j hj h]
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have z := bound.trans (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
  have e := mul_le_mul_of_nonneg_left small (sq_nonneg (s.card:ℝ))
  have a : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have w : (s.card:ℝ) ≤ 2*D := by
    apply le_of_mul_le_mul_left _ a
    linarith only [z,e]
  exact_mod_cast w

end Sketch
end BGT.Gap.Power.Rotations
