/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Casimir

/-! The skew sum of differentiated alternating traces approximates the target residual pointwise. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

def localDiff (R : Fin 4 → E →L[ℝ] E) (P B X Y : E →L[ℝ] E) (k : ℕ) (C : E →L[ℝ] E) :=
  tau (B*C*insertions X Y (tiltGen R P C) k)

def fullDiff (R : Fin 4 → E →L[ℝ] E) (P B X Y : E →L[ℝ] E) (k : ℕ) :=
  (-8*(dR E)⁻¹) * ∑ i, ∑ j, localDiff R P B X Y k (crossGen (b i) (b j))

omit [FiniteDimensional ℝ E] in
theorem interchange_finset {T : Type} (s : Finset T) (f : I → I → T → ℝ) :
    ∑ i, ∑ j, ∑ r ∈ s, f i j r = ∑ r ∈ s, ∑ i, ∑ j, f i j r := by
  rw [sum_comm (f := fun r i => ∑ j, f i j r)]
  exact sum_congr rfl fun i _ => sum_comm

theorem fullDiff_eq (R : Fin 4 → E →L[ℝ] E) (P B X Y : E →L[ℝ] E) (k : ℕ) :
    fullDiff b R P B X Y k =
      ∑ i ∈ range (k+1), (skewSumTest b R P B ((Y*X)^i) (altWord X Y (k-i)) -
        skewSumTest b R P B (altWord X Y i) ((X*Y)^(k-i))) := by
  unfold fullDiff
  simp only [localDiff,insertions,Finset.mul_sum (range (k+1)),map_sum]
  rw [interchange_finset,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [insertTerm,mul_sub,map_sub,sum_sub_distrib,skewSumTest]

theorem fullDiff_bound (r : ∀ i, ‖R i‖ ≤ 1) (p : Shield Q R P ε)
    (y : ‖B‖ ≤ 1) (m : ‖X‖ ≤ 1) (d : ‖Y‖ ≤ 1) (k : ℕ) :
    |fullDiff b R P B X Y k - loopSum R B X Y k| ≤
      (k+1:ℝ) * (8*(2*ε+(dR E)⁻¹)) := by
  rw [fullDiff_eq,loopSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have aux {s t u v a : ℝ} (h : |s-t| ≤ 4*a) (g : |u-v| ≤ 4*a) :
      |(s-u)-(t-v)| ≤ 8*a := by
    rw [show s-u-(t-v) = s-t-(u-v) by ring]
    exact (abs_sub _ _).trans ((add_le_add h g).trans_eq (by ring))
  have e (i : ℕ) := aux
    (skewSumTest_bound b r p y (pow_small (mul_small d m) i) (alt_small m d (k-i)))
    (skewSumTest_bound b r p y (alt_small m d i) (pow_small (mul_small m d) (k-i)))
  simp only [loopTerm,sum_sub_distrib]
  exact (sum_le_sum fun i _ => e i).trans_eq (by simp [mul_add])

end Sketch
end BGT.Gap.Power.Rotations
