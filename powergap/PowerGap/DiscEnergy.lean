/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscGood

/-! Recover a square-sum estimate on a shorter prefix by finite Parseval quadrature. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

omit [FiniteDimensional ℝ E] in
theorem power_eval (N : ℕ) (V : Rot E) (ρ : ℝ) (z : ℂ) :
    signal N V (ρ*z) = z * poly N (fun i => (↑(ρ^(i+1)*coeff V i):ℂ)) z := by
  unfold signal realPoly poly
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,pow_succ]
  ring

omit [FiniteDimensional ℝ E] in
theorem signal_energy (N : ℕ) (V : Rot E) (ρ : ℝ) :
    ∑ k ∈ range N, ‖signal N V (ρ*phase N k)‖^2 =
      (N:ℝ)*∑ i ∈ range N, (ρ^(i+1)*coeff V i)^2 := by
  have r := parseval (N := N) le_rfl (fun i => (↑(ρ^(i+1)*coeff V i):ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at r
  refine Eq.trans (sum_congr rfl fun k hk => ?_) r
  rw [power_eval,norm_mul,phase_norm ((Nat.zero_le k).trans_lt (mem_range.mp hk)),one_mul]

def Light (L : ℕ) (V : Rot E) := ∑ i ∈ range L, coeff V i ^ 2 ≤ 1/100

omit [FiniteDimensional ℝ E] in
theorem signal_light (p : 0 < N) (d : L ≤ N) (e : 0 ≤ ρ) (j : ρ ≤ 1) (k : 1/2 ≤ ρ^L)
    (small : ∑ i ∈ range N, ‖signal N V (ρ*phase N i)‖^2 ≤ (N:ℝ)/400) :
    Light L V := by
  rw [signal_energy] at small
  have a : ∑ i ∈ range N, (ρ^(i+1)*coeff V i)^2 ≤ 1/400 := by
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
    exact small.trans_eq (by ring)
  have b := (sum_le_sum_of_subset_of_nonneg (range_mono d) (fun _ _ _ => sq_nonneg _)).trans a
  have c (i : ℕ) (hi : i ∈ range L) :
      (1/2:ℝ)^2 * coeff V i ^ 2 ≤ (ρ^(i+1)*coeff V i)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (k.trans (pow_le_pow_of_le_one e j (mem_range.mp hi))) 2) (sq_nonneg _)
  have h := (sum_le_sum c).trans b
  rw [← mul_sum] at h
  unfold Light
  linarith only [h]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
