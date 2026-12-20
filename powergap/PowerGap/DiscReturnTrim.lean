/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnCancel
public import PowerGap.DiscEnergy

/-! Discarding the final powers gives a shorter polynomial on the same grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


theorem signal_trim (V : Rot E) (l : m ≤ N) (u : ‖z‖ ≤ 1) :
    ‖signal N V z - signal m V z‖ ≤ N*‖z‖^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [signal_form,signal_form,sum_range_add,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => ‖z‖^m) ?_).trans ?_)
  · intro i _
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have a : |coeff V (m+i)| ≤ 1 := (tau_bound _).trans (norm_op _)
    exact (mul_le_of_le_one_left (by positivity) a).trans (pow_le_pow_of_le_one
      (norm_nonneg z) u (by omega))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by simp) (by positivity)

omit [FiniteDimensional ℝ E] in
theorem trim_energy (V : Rot E) (l : m ≤ N) (ρ : ℝ) :
    ∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2 =
      (N:ℝ)*∑ i ∈ range m, (ρ^(i+1)*coeff V i)^2 := by
  have r := parseval l (fun i => (↑(ρ^(i+1)*coeff V i):ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at r
  refine Eq.trans (sum_congr rfl fun k hk => ?_) r
  rw [power_eval,norm_mul,phase_norm ((Nat.zero_le k).trans_lt (mem_range.mp hk)),one_mul]

omit [FiniteDimensional ℝ E] in
theorem trim_light (p : 0 < N) (a : m ≤ N) (d : K ≤ m) (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : 1/2 ≤ ρ^K)
    (small : ∑ i ∈ range N, ‖signal m V (ρ*phase N i)‖^2 ≤ (N:ℝ)/400) : Light K V := by
  rw [trim_energy V a] at small
  have l : ∑ i ∈ range m, (ρ^(i+1)*coeff V i)^2 ≤ 1/400 := by
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
    exact small.trans_eq (by ring)
  have b := (sum_le_sum_of_subset_of_nonneg (range_mono d) (fun _ _ _ => sq_nonneg _)).trans l
  have c (i : ℕ) (hi : i ∈ range K) :
      (1/2:ℝ)^2 * coeff V i ^ 2 ≤ (ρ^(i+1)*coeff V i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (k.trans (pow_le_pow_of_le_one e j (mem_range.mp hi))) 2) (sq_nonneg _)
  have g := (sum_le_sum c).trans b
  rw [← mul_sum] at g
  unfold Light
  linarith only [g]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
