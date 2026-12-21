/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkEnergy

/-! Charging a spectral concentration to a sum of positive parts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {I : Type} {A : Finset I} {f : I → ℝ} {D F x : ℝ}

theorem square_charge (c : 0 ≤ D) (p : 0 ≤ x) (pos : ∀ i ∈ A, 0 ≤ f i)
    (up : ∀ i ∈ A, f i ≤ N) (dom : ∑ i ∈ A, f i ≤ F)
    (small : F ≤ 16*D → ∀ i ∈ A, f i ≤ (K:ℝ)/16)
    (big : 16*D < F → F ≤ 16*D*x) :
    ∑ i ∈ A, (f i)^2 ≤ ((K:ℝ)/16)*∑ i ∈ A, f i + 16*N*D*x := by
  rcases le_or_gt F (16*D) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (small h i hi) (pos i hi)
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sum_nonneg pos))
  have q : ∑ i ∈ A, (f i)^2 ≤ (N:ℝ)*∑ i ∈ A, f i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (up i hi) (pos i hi)
  exact (q.trans (mul_le_mul_of_nonneg_left (dom.trans (big h)) (by positivity))).trans_eq (by ring)

theorem many_large {w : I → ℕ → ℝ} {H : ℕ → ℝ}
    (np : 0 < N)
    (mass : ∀ i ∈ A, ∑ k ∈ range N, w i k = N)
    (energy : ∀ i ∈ A, (N:ℝ)*K ≤ 8 * ∑ k ∈ range N, w i k ^ 2)
    (cost : ∀ k ∈ range N, ∑ i ∈ A, w i k ^ 2 ≤
      ((K:ℝ)/16)*∑ i ∈ A, w i k + 16*N*D*H k) :
    (A.card:ℝ)*K ≤ 256*D*∑ k ∈ range N, H k := by
  have a := sum_le_sum cost
  have b := sum_le_sum energy
  have c : ∑ i ∈ A, ∑ k ∈ range N, w i k = A.card*(N:ℝ) := by
    rw [sum_congr rfl mass,sum_const,nsmul_eq_mul]
  rw [sum_add_distrib, ← mul_sum,← mul_sum,sum_comm,sum_comm (s := range N) (t := A),c] at a
  rw [sum_const,nsmul_eq_mul,← mul_sum] at b
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  linarith only [b,a]

end BGT.Gap.Power.Rotations.Sketch.Bulk
