/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EnergySpread

/-! Sum the projected Gram matrix by its row bounds, charging the rank only for pieces in the same slot. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : Type} [Fintype A] [Fintype B] {d r : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem grouped_cost {J : Type} [Fintype J] (w : J → J → ℝ) (Y : J → E)
    (f : J → ℝ) (p : ∀ i j, 0 ≤ w i j) (sym : ∀ i j, w i j = w j i)
    (lim : ∀ i, ∑ j, w i j ≤ r)
    (cap : ∀ i j, d*⟪Y i,Y j⟫ ≤ w i j*(f i*f j)) :
    d*‖∑ i, Y i‖^2 ≤ r*∑ i, f i^2 := by
  have row (i : J) : ∑ j, w i j*f i^2 ≤ r*f i^2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (lim i) (sq_nonneg _)
  have col (j : J) : ∑ i, w i j*f j^2 ≤ r*f j^2 := by
    simp_rw [show ∀ i, w i j = w j i from fun i => sym i j]
    exact row j
  have t (i j : J) :
      2*d*⟪Y i,Y j⟫ ≤ w i j*f i^2 + w i j*f j^2 := by
    linarith only [cap i j,mul_nonneg (p i j) (sq_nonneg (f i-f j))]
  have total := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => t i j))
  simp only [sum_add_distrib,← mul_sum,← inner_sum,← sum_inner,real_inner_self_eq_norm_sq] at total
  have a := sum_le_sum (s := univ) fun i _ => row i
  have b := sum_le_sum (s := univ) fun i _ => col i
  rw [sum_comm] at b
  rw [← mul_sum] at a b
  linarith only [total,a,b]

theorem grouped_rank (rp : 0 ≤ r) (Y : A × B → E) (f : A × B → ℝ)
    (cap : ∀ i j : A × B, i.1 = j.1 → d*⟪Y i,Y j⟫ ≤ r*(f i*f j))
    (off : ∀ i j : A × B, i.1 ≠ j.1 → d*⟪Y i,Y j⟫ ≤ f i*f j)
    (pos : ∀ i, 0 ≤ f i) :
    d*‖∑ i, Y i‖^2 ≤ (Fintype.card B*r+Fintype.card (A × B))*(∑ i, f i^2) := by
  classical
  let w (i j : A × B) := (if j.1 = i.1 then r else 0)+1
  refine grouped_cost w Y f (fun i j => ?_) (fun i j => ?_) (fun i => ?_) ?_
  · unfold w
    split <;> positivity
  · simp only [w,eq_comm]
  · simp only [w,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [Fintype.sum_prod_type,sum_comm]
    simp
  intro i j
  have g := mul_nonneg (pos i) (pos j)
  unfold w
  split
  next h => exact (cap i j h.symm).trans (mul_le_mul_of_nonneg_right (by linarith) g)
  next h => simpa using off i j (Ne.symm h)

end Sketch
end BGT.Gap.Power.Rotations
